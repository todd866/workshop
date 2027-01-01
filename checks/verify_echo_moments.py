"""Check the cubic witness by integrating endpoint powers exactly."""
import csv
import io
import sys
from zipfile import ZipFile

from verify_echo_adaptation import PERIODS, Q
from verify_echo_polarity import check


def moments(path):
    check(path)
    with ZipFile(path) as z, z.open('Data.Figure.2b.txt') as raw:
        rows = [r for r in csv.DictReader(io.TextIOWrapper(raw), delimiter='\t')
                if r['Experiment'] == '12']
    expected = [(4763505, 5389816), (4533637, 4773964), (3125633, 3473052),
                (2614348, 2697755), (2339418, 3093963)]
    for p, limits in zip(PERIODS, expected, strict=True):
        values = [Q(r['Growth.Rate'])*10**9 for r in rows
                  if int(r['Switch.Period']) == p]
        assert (min(values), max(values)) == limits
        n = p // 12
        h = 1/(1+Q(9,50)**n)
        l = 1-h
        # Scale all moments by the common constant log(50/9).
        first, second, third = [(h**k-l**k)/(n*k) for k in (1,2,3)]
        assert first == 2*second
        rate = 1994000 + 16800000*third
        assert limits[0] <= rate <= limits[1]
        print(p, round(float(rate), 3), 'nearest edge',
              round(float(min(rate-limits[0],limits[1]-rate)), 3))


if __name__ == '__main__':
    moments(sys.argv[1])
