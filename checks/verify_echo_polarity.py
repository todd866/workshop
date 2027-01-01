"""Exact four-period obstruction. Supply Duveau Figure 2 source archive."""
import csv
import io
import sys
from zipfile import ZipFile

from verify_echo_adaptation import Q, audit, PERIODS


def check(path):
    # Includes the archive hash and the signed two-mode witness.
    audit(path)
    with ZipFile(path) as z, z.open('Data.Figure.2b.txt') as raw:
        rows = [r for r in csv.DictReader(io.TextIOWrapper(raw), delimiter='\t')
                if r['Experiment'] == '12']
    weights = (-9, 29, 0, -100, 80)
    extreme = []
    for p, w in zip(PERIODS, weights):
        values = [Q(r['Growth.Rate'])*10**9 for r in rows
                  if int(r['Switch.Period']) == p]
        assert len(values) == 5
        extreme.append(min(w*x for x in values))
    gap = sum(extreme)
    assert gap == 345069
    print('Minimum contrast in 1e-9/min', gap)
    print('Necessary symmetric widening in 1e-9/min', gap/sum(map(abs,weights)))


if __name__ == '__main__':
    check(sys.argv[1])
