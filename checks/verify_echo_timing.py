"""Balanced cross-experiment timing contrasts in Duveau Figure 2."""
import hashlib
import sys
from itertools import groupby
from pathlib import Path
from statistics import mean
from zipfile import ZipFile

from verify_echo_adaptation import Q, SHA
from verify_echo_switch_rate import SUPP, read


def blocks(field, series):
    p = int(field['Switch.Period'])
    rows = sorted((r for r in series if all(r[k]==field[k] for k in
                   ('Experiment','Strain','Position','Switch.Period'))
                   and int(field['First.Frame'])<=int(r['Frame'])<=int(field['Last.Frame'])
                   and r['Cumulative.Relative.New']!='NA'), key=lambda r:int(r['Time.Relative']))
    for _, group in groupby(rows, key=lambda r:r['Switch']):
        block = list(group)
        times = [int(r['Time.Relative']) for r in block]
        if times != [times[0]+360*i for i in range(p//12)]:
            continue
        label = block[0]['Medium']
        assert all(r['Medium']==label for r in block)
        def counts(row):
            d = int(row['N.Cells.Tracked.In'])
            return [Q(int(row[k]),d) for k in ('N.Cells.New','N.Divisions')]
        values = []
        for r, end in zip(block,block[1:]):
            delta = Q(end['Cumulative.Relative.New'])-Q(r['Cumulative.Relative.New'])
            assert abs(delta-counts(end)[0]) <= Q(1,10**8)
            values.append([delta,counts(r)[0],counts(r)[1],counts(end)[1]])
        yield label, values


def chamber(field, series):
    bins = {'ON': [], 'OFF': []}
    for label, values in blocks(field, series):
        k = len(values)//2
        assert k > 0
        bins[label].append([(mean(col[:k])*1000/6,mean(col[-k:])*1000/6)
                            for col in zip(*values)])
    assert all(bins.values())
    return [[mean(segment[j][age] for segment in bins[label])
             for label in ('ON','OFF') for age in (0,1)] for j in range(4)]


def coefficient(y, code):
    return mean(x*b for x,b in zip(y,code,strict=True))


def loss(y, pred):
    return mean((x-z)**2 for x,z in zip(y,pred,strict=True))


def transfer(source, target, code, fraction):
    avg = [mean(col) for col in zip(*source)]
    weight = fraction*coefficient(avg,code)
    base = [mean(avg[:2])]*2 + [mean(avg[2:])]*2
    fitted = [x+weight*b for x,b in zip(base,code)]
    gains = [loss(y,base)-loss(y,fitted) for y in target]
    assert all(g==weight*(2*coefficient(y,code)-weight)
               for y,g in zip(target,gains))
    return mean(gains),sum(g>0 for g in gains)


def check(fig, supp):
    assert hashlib.sha256(Path(fig).read_bytes()).hexdigest()==SHA
    assert hashlib.sha256(Path(supp).read_bytes()).hexdigest()==SUPP
    with ZipFile(fig) as z:
        fields = read(z,'Data.Figure.2a.txt')
    with ZipFile(supp) as z:
        series = [r for key in ('a-c','d-f') for r in
                  read(z,'Data.Figure.2.Supplement.2'+key+'.txt')]
    for p in (48,96,192):
        groups = {e:[chamber(f,series) for f in fields if f['Experiment']==e
                     and int(f['Switch.Period'])==p] for e in ('11','47')}
        assert tuple(map(len,groups.values()))=={48:(2,5),96:(3,5),192:(3,4)}[p]
        for name,code in [('age',(-1,1,-1,1)),('joint',(-1,1,1,-1))]:
            ratios, jack, signs = [], [], []
            for j in range(4):
                a,b = [[row[j] for row in group] for group in groups.values()]
                x,y = [mean(coefficient(row,code) for row in arm) for arm in (a,b)]
                for arm,other in ((a,y),(b,x)):
                    for i in range(len(arm)):
                        omit = mean(coefficient(row,code) for row in arm[:i]+arm[i+1:])
                        jack.extend((2*omit/other,2*other/omit))
                ratios.extend((2*x/y,2*y/x))
                full = [transfer(s,t,code,1)[0] for s,t in ((a,b),(b,a))]
                half = [transfer(s,t,code,Q(1,2)) for s,t in ((a,b),(b,a))]
                signs.append((sum(g>0 for g in full),sum(g>0 for g,_ in half)))
                print(p,name,j,*[round(float(z),4) for z in (x,y,*full,*(g for g,_ in half))],
                      [wins for _,wins in half])
            expected = {(48,'age'):(4,4), (48,'joint'):(1,2),
                        (96,'age'):(5,7), (96,'joint'):(4,6),
                        (192,'age'):(2,2), (192,'joint'):(5,8)}
            assert tuple(map(sum,zip(*signs))) == expected[p,name]
            if (p,name)==(192,'joint'):
                assert Q(65599,100000)<min(ratios)<Q(656,1000)
                assert Q(31352,100000)<min(jack)<Q(31353,100000)
            else:
                assert min(jack)<0
                if (p,name)==(96,'age'):
                    assert Q(757,10000)<min(ratios)<Q(758,10000)
                else:
                    assert min(ratios)<0
            print(p,name,'upper limits (negative means no transfer)',
                  float(min(ratios)),float(min(jack)),signs)


if __name__ == '__main__':
    check(*sys.argv[1:])
