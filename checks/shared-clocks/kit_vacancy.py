"""Recurrent event policies, spatial replacement, and integer certificates."""
from collections import Counter
from fractions import Fraction as F
from subprocess import Popen, PIPE
import sys

import kit_trit as K
from kit_scout import attempt, step, cut_count, LOADS, outcome
from kit_trit import FREE, TAGS, receipts, send, receive

if not __debug__:
    raise RuntimeError("enable assertions")

S = 9*10**25
CODE = ((0, 2, 1), (1, 0, 2))


def rules(tool, pre, post, veto):
    """Freeze tables from the earlier single-decision experiment before testing."""
    with Popen([tool], stdin=PIPE, stdout=PIPE) as proc:
        v, t = K.values(proc, post, pre)
        gains = K.advantages(v, veto[0])
        test = K.advantages(t, veto[0])
        z, _, _ = K.visits(proc, pre, 0, CODE)
        _, _, bare, _ = K.score(gains, z, 3, "bare", test)
        _, _, _, edits = K.score(gains, z, 3, "installed", test, bare)
        options = {}
        for k in (1, 2, 3):
            for pair in K.codes(k):
                if K.commuting(pair):
                    zj, _, _ = K.visits(proc, pre, 0, pair)
                    val, _, _, policy = K.score(gains, zj, k, "installed", test, bare)
                    if k not in options or val > options[k][0]:
                        options[k] = val, pair, policy
        proc.stdin.close()
        assert proc.wait() == 0
    assert len(edits) == 48
    return bare, edits, options


def physical(ids, post):
    """Reconstruct action-labelled rows, keeping recipients and pulse directions."""
    graph = []
    for (x, m), a in ids.items():
        assert a == len(graph)
        reward, tree, base = post[a]
        row = Counter()
        choices = ()
        view = None
        if outcome(x) != "empty":
            for i in range(3):
                work = attempt(x, i, LOADS)
                options = step(x, m, i, LOADS, TAGS)
                if work is not None:
                    marks = {FREE if cut_count(y) else mark for y, mark in options}
                    mark, = marks
                    for y, w, _, mask in receipts(x, i, work):
                        row[ids[y, mark], i, mask & 1] += w
                elif i == 0 and m == FREE and not cut_count(x):
                    # With a trail in a triangle, the free site's two neighbours
                    # are marked and it cannot open. After a cut marks have no effect.
                    choices = tuple(ids[pair] for pair in options)
                    view = x[-1], x[0]
                    assert 1 <= len(choices) <= 2 and len(set(options.values())) == 1
                else:
                    for (y, mark), w in options.items():
                        row[ids[y, FREE if cut_count(y) else mark], -1, 0] += w
        check = Counter()
        for (dest, _, _), w in row.items():
            check[dest] += w
        for dest in choices:
            check[dest] += 40//len(choices)
        assert check == Counter(dict(base))
        graph.append((tuple((*key, w) for key, w in row.items()), choices, view, reward, tree))
    return graph


def expand(graph, bare, changes, code, share):
    """share out of 20 veto proposals consult the table. The rest use the scout."""
    k = len(code[0]) if code else 0
    states = [(j, k) for j in range(9)]
    ids = {s: j for j, s in enumerate(states)}
    rows = []
    for a, key in states:
        fixed, choices, view, reward, tree = graph[a]
        dests = Counter()
        fee = switched = 0
        for b, i, funded, w in fixed:
            new = key
            if code:
                if key == k and funded:
                    new = 0
                    fee += w
                elif key < k and i in (1, 2):
                    new = code[2-i][key]
            dests[b, new] += w
        if choices:
            action = bare.get((view, None), 0)
            if (view, key) in changes:
                switched = 2*share
                action = changes[view, key]
            selected = (a, *choices)[action]
            dests[selected, key] += 2*share
            for b in choices:
                dests[b, key] += (40-2*share)//len(choices)
        row = []
        for s, w in dests.items():
            if w:
                if s not in ids:
                    ids[s] = len(states)
                    states.append(s)
                row.append((ids[s], w))
        assert sum(w for _, w in row) == (120 if row else 0)
        rows.append((row, reward, fee, tree, switched))
    return rows, states


def verify(proc, rows, keep=False):
    send(proc, len(rows))
    for row, *_ in rows:
        send(proc, len(row), *(x for arc in row for x in arc))
    z = receive(proc, len(rows))
    res = [-120*64*x for x in z]
    for i in range(9):
        res[i] += 120*64*(S//9)
    raw = fee = tree = overrides = 0
    for i, (row, g, f, t, o) in enumerate(rows):
        for b, w in row:
            res[b] += 63*w*z[i]
        raw += g*z[i]
        fee += f*z[i]
        tree += t*z[i]
        overrides += o*z[i]
    error = F(sum(map(abs, res)), 120*S)
    assert error < F(1, 10**14), float(error)
    assert 0 <= fee <= 120*S
    results = F(raw, 120*S), F(fee, 120*S), F(tree, 64*S), F(overrides, 120*S), error
    return (results, z) if keep else results


def improve(proc, program, graph, bare):
    """A local memoryless challenger using recurrent occupancy and continuation values."""
    order = range(len(graph))
    physical = []
    for a, (fixed, choices, view, g, tree) in enumerate(graph):
        row = Counter()
        for b, _, _, w in fixed:
            row[b] += w
        if choices:
            j = bare.get((view, None), 0)
            row[(a, *choices)[j]] += 20
            for b in choices:
                row[b] += 20//len(choices)
        physical.append((g, tree, tuple(row.items())))
    visits, z = verify(proc, [(row, g, 0, t, 0) for g, t, row in physical], True)
    with Popen([program], stdin=PIPE, stdout=PIPE) as worker:
        values, _ = K.values(worker, physical, [])
        worker.stdin.close()
        assert worker.wait() == 0
    table = {}
    for a in order:
        _, choices, view, _, _ = graph[a]
        if choices:
            scores = table.setdefault((view, None), [0]*(1+len(choices)))
            for j, b in enumerate((a, *choices)):
                scores[j] += z[a]*values[b]
    return visits, {key: row.index(max(row)) for key, row in table.items()}, values


def refine(proc, graph, bare, values, code):
    rows, states = expand(graph, bare, {}, code, 10)
    old, z = verify(proc, rows, True)
    table = {}
    for i, (a, key) in enumerate(states):
        _, choices, view, _, _ = graph[a]
        if choices:
            scores = table.setdefault((view, key), [0]*(1+len(choices)))
            for j, b in enumerate((a, *choices)):
                scores[j] += z[i]*values[b]
    changes = {}
    for (view, key), row in table.items():
        prev = bare.get((view, None), 0)
        if row[prev] < max(row):
            changes[view, key] = row.index(max(row))
    del rows, states, z
    rows, _ = expand(graph, bare, changes, code, 10)
    result = verify(proc, rows)
    print("recurrent", code, "changes", len(changes), "result", *map(float,result),
          "gross gain", float(result[0]-old[0]), "tree delta", float(result[2]-old[2]))
    return old, result, changes


def runs(program, graph, bare, edits, options, value_tool):
    with Popen([program], stdin=PIPE, stdout=PIPE) as proc:
        def run(name, policy, code=None, base_table=bare):
            changes = {key: new for _, key, _, new, _ in policy}
            rows, _ = expand(graph, base_table, changes, code, 10)
            r = verify(proc, rows)
            print(name, len(rows), *[float(x) for x in r])
            return r

        transferred = run("transferred", edits, CODE)
        for it in range(4):
            base, competitor, values = improve(proc, value_tool, graph, bare)
            diff = sum(bare.get(key, 0) != act for key, act in competitor.items())
            print("bare", it, *map(float, base), "suggested changes", diff)
            if it == 0:
                assert transferred[0] > base[0] + F(18, 10**6)
                assert transferred[2] > base[2] + F(2, 10**8)
            if not diff or it == 3:
                break
            bare = competitor
        assert diff == 0 and base[0] > transferred[0] + F(1, 10**4)
        gains = []
        for code in (CODE, options[3][1], options[2][1], options[1][1]):
            old, result, _ = refine(proc, graph, bare, values, code)
            assert abs(old[0]-base[0]) < F(1, 10**12)
            gain = result[0]-base[0]
            gains.append(gain)
            assert F(53287812, 10**8) < result[1] < F(53287814, 10**8)
            if code == CODE:
                assert F(354289, 10**11) < gain < F(354290, 10**11)
                assert -F(18426, 10**12) < result[2]-base[2] < -F(18425, 10**12)
            if len(code[0]) == 1:
                assert result[2]-base[2] > F(8, 10**10)
        assert all(x-y > F(4, 10**7) for x, y in zip(gains, gains[1:]))
        assert gains[-1] > F(8, 10**7)
        proc.stdin.close()
        assert proc.wait() == 0


if __name__ == "__main__":
    ids, post, pre, veto = K.graphs()
    bare, edits, options = rules(sys.argv[1], pre, post, veto)
    graph = physical(ids, post)
    runs(sys.argv[2], graph, bare, edits, options, sys.argv[1])
