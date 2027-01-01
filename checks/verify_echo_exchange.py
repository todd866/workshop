"""Synthetic paired amplitudes only. No reconstructed single-cell traces."""
from collections import Counter
from fractions import Fraction as Q


def score(x,y):
    if not x or not y:
        return 'first only' if x else 'second only' if y else 'neither'
    if 20*x > 21*y:
        return 'down'
    if 20*x < 19*y:
        return 'up'
    return 'tie'


def read(x,g):
    return g*x if g*x >= 10 else 0


def counts(rows,g):
    return Counter(score(read(x,g),read(y,g)) for x,y in rows)


if __name__ == '__main__':
    for x in range(101):
        for y in range(101):
            d = score(x,y) == 'down'
            rev = score(y,x) == 'down'
            assert not (d and rev)
            assert score(x,y) != 'up' or rev
            for g in (1,2,3):
                assert score(g*x,g*y) == score(x,y)
                if score(read(x,g),read(y,g)) == 'tie':
                    assert score(x,y) == 'tie'
                assert (score(read(x,g),read(y,g))=='down') == (d and g*y>=10)
    # A reciprocal of a down pair can be a tie under additive ratio tolerance.
    assert score(41,39) == 'down' and score(39,41) == 'tie'
    sharp = [(30,20)]*28+[(20,30)]*18+[(41,39)]*27+[(39,41)]*27
    a = counts(sharp,1)
    assert (a['down'],a['up'],a['tie']) == (55,18,27)
    assert sum(score(y,x)=='down' for x,y in sharp)==45
    rows = [(30,20)]*28+[(15,6)]*27+[(20,30)]*18+[(20,20)]*3
    rows += [(20,0)]*12+[(0,20)]*12
    before,after = counts(rows,2),counts(rows,1)
    assert before['down']==55 and before['up']==18 and after['down']==28
    assert after['first only']-before['first only']==27
    assert after['tie'] <= before['tie']
    # Dropping double zeros can inflate the fraction of ties.
    example = [(6,6)]*40+[(10,10)]*10+[(6,9)]*150
    full,dim = counts(example,2),counts(example,1)
    assert full['tie']==50 and dim['tie']==10 and dim['neither']==190
    print(before,after)
    print('relative drop of reported means',float(1-Q(5544,7714)))
