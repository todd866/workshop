"""Compare half-cycle partners in the Duveau experiments 11, 12 and 47 source tables."""
import hashlib
import sys
from pathlib import Path
from statistics import mean
from zipfile import ZipFile

from verify_echo_adaptation import Q, SHA, PERIODS
from verify_echo_switch_rate import SUPP, read


def contrasts(field, series):
    period = int(field['Switch.Period'])
    h = period*30
    rows = [r for r in series if all(r[k] == field[k] for k in
            ('Experiment','Strain','Position','Switch.Period'))
            and int(field['First.Frame']) <= int(r['Frame']) <= int(field['Last.Frame'])
            and r['Cumulative.Relative.New'] != 'NA']
    b = {int(r['Time.Relative']): r for r in rows}
    assert len(b) == len(rows) and b
    assert all(r['Environment.2']=='Glu2Sor1' for r in rows)
    windows = {}
    for t, r in b.items():
        if t+360 not in b or r['Medium'] != b[t+360]['Medium']:
            continue
        end = b[t+360]
        delta = Q(end['Cumulative.Relative.New'])-Q(r['Cumulative.Relative.New'])
        def per_cell(k, row):
            return Q(int(row[k]),int(row['N.Cells.Tracked.In']))
        assert abs(delta-per_cell('N.Cells.New',end)) <= Q(1,10**8)
        windows[t] = (delta,per_cell('N.Cells.New',r),
                      per_cell('N.Divisions',r),per_cell('N.Divisions',end))
    out = []
    for label in ('ON','OFF'):
        sign = 1 if label == 'OFF' else -1
        starts = [t for t in windows if t-h in windows and t+h in windows
                  and b[t]['Medium'] == label and
                  b[t-h]['Medium'] == b[t+h]['Medium'] != label]
        if not starts:
            assert period == 12
            continue
        out.append([mean(sign*(2*windows[t][j]-windows[t-h][j]-windows[t+h][j])
                         for t in starts)*1000/12 for j in range(4)])
    return out


def check(fig, supp, exp, panel, counts, expected):
    assert hashlib.sha256(Path(fig).read_bytes()).hexdigest() == SHA
    assert hashlib.sha256(Path(supp).read_bytes()).hexdigest() == SUPP
    with ZipFile(fig) as z:
        fields = [r for r in read(z,'Data.Figure.2'+panel+'.txt') if r['Experiment']==exp]
    with ZipFile(supp) as z:
        series = [r for key in ('a-c','d-f') for r in
                  read(z,'Data.Figure.2.Supplement.2'+key+'.txt') if r['Experiment']==exp]
    assert len(fields)==sum(counts)
    assert all(f['Environment.2']==('Glu0' if exp=='12' else 'Glu2Sor1') for f in fields)
    for p,count in zip(PERIODS,counts,strict=True):
        results = [contrasts(f,series) for f in fields if int(f['Switch.Period'])==p]
        assert len(results)==count
        if p==12:
            assert not any(results)
            continue
        totals = []
        for j in range(4):
            values = [mean(pair[j] for pair in chamber) for chamber in results]
            totals.append(sum(all(pair[j]>0 for pair in chamber) for chamber in results))
            print(exp,p,j,sum(v>0 for v in values),round(float(min(values)),4),
                  round(float(max(values)),4),
                  sum(all(pair[j]>0 for pair in chamber) for chamber in results))
        assert tuple(totals)==expected[p]


if __name__ == '__main__':
    check(*sys.argv[1:],'12','b',(5,5,5,5,5),
          {24:(1,4,3,4),48:(5,)*4,96:(5,)*4,192:(5,)*4})
    check(*sys.argv[1:],'11','a',(5,3,2,3,3),
          {24:(2,3,1,3),48:(2,)*4,96:(3,)*4,192:(3,)*4})
    check(*sys.argv[1:],'47','a',(5,5,5,5,4),
          {24:(4,5,3,5),48:(3,4,5,5),96:(5,)*4,192:(3,)*4})
