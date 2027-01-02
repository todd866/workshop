"""Exact Fraction upper envelope of S_s(r) = 22*potential(matrix, s) + (r - 1)*W(s) for r >= 0."""
from verify_transfer_contest_scale import F, directed, examples, founder, levels, policies, potential


def exact_w(matrix, s, t):
    pay = directed(matrix, s, t)
    assert not any(isinstance(v, float) for v in pay)
    return founder(tuple(F(v) for v in pay), 22)


def score_lines(matrix):
    """Return {s: (slope, intercept)} for S_s(r) = W(s)*r + (22*P(s) - W(s))."""
    lines = {}
    for s in policies:
        p = F(potential(matrix, s))
        w = exact_w(matrix, (), s)
        lines[s] = (w, 22 * p - w)
    return lines


def eval_line(line, r):
    m, b = line
    return m * r + b


def check(matrix):
    lines = score_lines(matrix)
    full = tuple(levels)
    assert len(lines) == 32 and lines[()] == (0, 0)
    assert lines[full] == (-4504, F(151468, 25))
    r = -lines[full][1] / lines[full][0]
    assert r == F(37867, 28150) and eval_line(lines[full], r) == 0

    for s in policies:
        for t in policies:
            assert exact_w(matrix, s, t) == lines[t][0] - lines[s][0]

    gaps = {}
    for s, line in lines.items():
        if s in ((), full):
            continue
        # Strict at both endpoints implies strict inside by affinity.
        assert line[1] < lines[full][1]
        gaps[s] = -eval_line(line, r)
        assert gaps[s] > 0
        # Beyond the tie the zero line stays ahead.
        assert line[0] < 0
    assert len(gaps) == 30
    print("tie", r, "closest", min(gaps, key=gaps.get),
          "gap range", float(min(gaps.values())), float(max(gaps.values())))


if __name__ == "__main__":
    for example in examples:
        check(example)
