"""Read the unmodified open Figure 7 archive. No individual trajectories."""
import csv
import hashlib
import io
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
from statistics import mean
import sys
from zipfile import ZipFile

SHA = '064093e91ace289217ccefe6bf6c2df2ac5be77f8d1c39f528fcab9b5613c9ad'
# Names refer to glucose availability in the file. Use media to label stresses.
AS = ('Glu0','Glu2Sor1')
IPS = ('Glu2','Glu0Sor1')


def panel(z,letter,align=True,filtered=True,balanced=False):
    with z.open('Data.Figure.7'+letter+'.txt') as stream:
        rows = list(csv.DictReader(io.TextIOWrapper(stream),delimiter='\t'))
    assert len(rows) == (2856 if letter=='b' else 2380)
    first = {}
    for r in rows:
        if r['Valve.Status']=='ON':
            k = r['Position']
            first[k] = min(first.get(k,999),int(r['Frame']))
    n = 96 if balanced else 100
    on = {pos:sum(r['Valve.Status']=='ON' and r['Position']==pos
                  and start <= int(r['Frame']) < start+n for r in rows)
          for pos,start in first.items()}
    fields = defaultdict(dict)
    for r in rows:
        arm = (r['Medium.OFF'],r['Medium.ON'])
        if arm not in (AS,IPS):
            continue
        assert r['Condition'] == ('Inphase' if arm==AS else 'Antiphase')
        pos = r['Position']
        t = int(r['Frame'])-(first[pos] if align else 12)
        if balanced and on[pos] != 48:
            continue
        if not 0<=t<n or (filtered and r['Autofocus']!='Passed'):
            continue
        labels = ('','.Mothers','.Daughters')
        if any(r['Mean.Fold.Change'+s]=='NA' for s in labels):
            continue
        total,m,d = (int(r['N.Cells'+s]) for s in labels)
        x,y,w = (Q(r['Mean.Fold.Change'+s]) for s in labels)
        assert m>0 and d>0 and m+d==total
        assert abs(total*x-m*y-d*w) < total*Q(1,10**10)
        assert pos not in fields[arm,t]
        fields[arm,t][pos] = (x,y,w)
    common = [t for t in range(n) if fields[AS,t] and fields[IPS,t]]
    def gap(t):
        a,b = [list(fields[arm,t].values()) for arm in (AS,IPS)]
        observed = mean(x[0] for x in a)-mean(x[0] for x in b)
        mixed = mean(min(x[1:]) for x in a)-mean(max(x[1:]) for x in b)
        worst = min(min(x[1:]) for x in a)-max(max(x[1:]) for x in b)
        assert worst <= mixed <= observed+Q(1,10**9)
        return observed,mixed,worst
    obs,mix,worst = zip(*(gap(t) for t in common))
    ns = [sum(len(fields[arm,t]) for t in common) for arm in (AS,IPS)]
    print(letter,align,filtered,balanced,len(common),ns,
          *(round(float(mean(v)),6) for v in (obs,mix,worst)),sum(i>0 for i in worst))
    assert mean(worst)>0


if __name__ == '__main__':
    source = Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(source).hexdigest()==SHA
    with ZipFile(io.BytesIO(source)) as archive:
        for letter in 'bc':
            for align,filtered in [(True,True),(False,True),(True,False)]:
                panel(archive,letter,align,filtered)
            panel(archive,letter,balanced=True)
            panel(archive,letter,balanced=True,filtered=False)
