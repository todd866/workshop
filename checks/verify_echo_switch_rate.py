"""Exact decimal audit of Duveau et al. Figure 3. Supply the pinned ZIP."""
import csv
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO,TextIOWrapper
from pathlib import Path
from statistics import mean
from sys import argv
from zipfile import ZipFile

SHA = 'c3c6633d65847471bf492f6275a8c84aa35743c1ea4aed223333c87a5d9b57e5'
SUPP = '96d1421e0e52504ffe829081c0646209c3deccbddef494d01d966f8685a14897'
RATE = 'Growth.Relative.New.Death'


def read(z,name):
    with z.open(name) as stream:
        return list(csv.DictReader(TextIOWrapper(stream),delimiter='\t'))


def slope_error(row,series):
    trace = [r for r in series if all(r[k]==row[k] for k in
             ('Experiment','Strain','Position','Switch.Period')) and
             int(row['First.Frame'])<=int(r['Frame'])<=int(row['Last.Frame'])
             and r['Cumulative.Relative.New'] != 'NA']
    assert all((r['Environment.2']!=row['Env.2']) == (row['Experiment']=='12')
               for r in trace)
    times = [int(r['Time.Relative']) for r in trace]
    assert len(times)>=90 and times == sorted(set(times))
    n = len(times)
    weights = [n*t-sum(times) for t in times]
    norm = sum(w*t for w,t in zip(weights,times))
    measured = 60*sum(w*Q(r['Cumulative.Relative.New']) for w,r in zip(weights,trace))/norm
    assert abs(measured-Q(row[RATE])) < Q(1,10**9)
    period = int(row['Switch.Period'])*60
    h = period//2
    offsets = {(-t+s)%period for t in times for s in (0,h)}
    def on(t):
        k,r = divmod(t,period)
        return k*h+min(r,h)
    def error(a):
        area = sum(w*on(t+a) for w,t in zip(weights,times))
        return abs(2*area-norm)
    return Q(max(map(error,offsets)),norm)


def audit(z,supp):
    series = [r for key in ("a-c","d-f") for r in read(supp,"Data.Figure.2.Supplement.2"+key+".txt")]
    rows = []
    for panel in ('a','b'):
        r = read(z,'Data.Figure.3'+panel+'.txt')
        for s in read(z,'Summary.Data.Figure.3'+panel+'.txt'):
            group = [i for i in r if i['Treatment']==s['Treatment']]
            assert len(group)==int(s['N'])
            assert abs(mean(Q(i[RATE]) for i in group)-Q(s['Growth.Rate.Mean'])) <= Q(1,10**9)
        rows.extend(r)
    assert len(rows)==61
    for experiment in ('12','11','47'):
        data = [i for i in rows if i['Experiment']==experiment]
        assert len({(i['Strain'],i['Env.1'],i['Env.2']) for i in data})==1
        e = max(slope_error(i,series) for i in data)
        groups = [[i for i in data if i['Switch.Period']==p] for p in ('24','96')]
        assert set(i['Position'] for i in groups[0]).isdisjoint(i['Position'] for i in groups[1])
        rates = [[1000*Q(i[RATE]) for i in g] for g in groups]
        hi,lo = rates if experiment=='12' else rates[::-1]
        assert min(hi)>max(lo)
        needed = (min(hi)-max(lo))/(min(hi)+max(lo))
        assert needed > e
        print(experiment,*[(len(g),round(float(mean(g)),5)) for g in rates],
              'required',float(needed),'grid',float(e))
    for experiment in ('31','46','51'):
        a,b = [[Q(i[RATE]) for i in rows if i['Experiment']==experiment and
                i['Treatment']==g] for g in 'CD']
        assert min(a)>max(b)
        print(experiment,'IPS/AS',float(mean(a)/mean(b)))


if __name__ == '__main__':
    data = Path(argv[1]).read_bytes()
    assert sha256(data).hexdigest()==SHA
    aux = Path(argv[2]).read_bytes()
    assert sha256(aux).hexdigest()==SUPP
    with ZipFile(BytesIO(data)) as archive, ZipFile(BytesIO(aux)) as supp:
        audit(archive,supp)
