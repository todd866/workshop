"""Choose one-bit encodings by empirical loss. Score on the exact distribution."""
from fractions import Fraction as F
from random import Random
from verify_echo_return import outcomes, bayes


def stats(rows):
    result = {}
    for key, target, weight in rows:
        n, s, ss = result.get(key, (0, 0, 0))
        result[key] = n+weight, s+weight*target, ss+weight*target**2
    return result


def compress(data, code):
    result = {}
    for key, (n, s, ss) in data.items():
        label = key[:3], code[key[3]]
        a, b, c = result.get(label, (0, 0, 0))
        result[label] = a+n, b+s, c+ss
    return result


def loss(data):
    return sum(ss-F(s*s, n) for n, s, ss in data.values())


def train(data, codes):
    # Exchange of bit labels is redundant. Ties go to the earliest mask.
    return min(codes, key=lambda code: loss(compress(data, code)))


def run(k):
    rows = list(outcomes(4, k))
    data = stats(rows)
    total = sum(w for _, _, w in rows)
    symbols = sorted({key[3] for key in data})
    codes = [dict(zip(symbols, [(mask >> j) & 1 for j in range(len(symbols))]))
             for mask in range(2**(len(symbols)-1))]
    def score(code):
        return loss(compress(data, code))/total
    best = train(data, codes)
    optimum = score(best)
    assert score(codes[0]) == bayes(3, k)
    print(k, 'binary optimum', optimum, float(optimum), best)
    if k == 3:
        means = {key[3]: F(s, n) for key, (n, s, _) in data.items()
                 if key[:3] == (0, -1, 0)}
        print('conditional means', means)
        assert len(set(means.values())) == 4
        code = {x: i for i, x in enumerate(means)}
        assert score({x: code.get(x, 0) for x in symbols}) == bayes(4, k) < optimum
    else:
        assert optimum == bayes(4, k) == 0
    for count in (24, 192, 1536):
        results, learned, short = [], [], []
        for seed in range(12):
            sample = Random(seed).choices(rows, weights=[w for _, _, w in rows], k=count)
            observed = stats((x, y, 1) for x, y, _ in sample)
            code = train(observed, codes)
            for mapping, dest in [(code, learned), (codes[0], short)]:
                fitted = {key: F(s, n) for key, (n, s, _) in compress(observed, mapping).items()}
                risk = 0
                for key, (n, s, ss) in compress(data, mapping).items():
                    pred = fitted.get(key, 0)
                    risk += ss-2*pred*s+n*pred**2
                dest.append(risk/total)
            results.append(score(code))
        print(k, count, 'optimal', results.count(optimum), '/12 mean risk',
              *[round(float(sum(arr)/len(arr)), 5) for arr in (results, learned, short)])


for amplitude in (3, 4):
    run(amplitude)
