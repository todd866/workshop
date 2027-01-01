"""Independent tail recurrence with fixed policy scores from verify_echo_support."""
from math import log, exp, expm1

H, S = 0.8115825274744592, 0.8351067411416554
G = S-H
D = .25*(1-S)-G
log_hit, log_miss = log(S/H), log((1-S)/(1-H))
boundary = log(G/(G-D))
# Payout event is count >= cutoff. Update a pair of binomial tails by
# adding or removing mass at the old boundary after one more trial.
tails = [0., 0.]
cut = 1
logmass = [0., 0.]  # probability of cut-1 at previous n
first = {}
minimum = (1., 0)
for n in range(1, 10001):
    wanted = min(n+1, int((boundary-n*log_miss)/(log_hit-log_miss))+1)
    assert wanted in (cut, cut+1)
    for i, p in enumerate([S, H]):
        if wanted == cut:
            tails[i] += p*exp(logmass[i])
            logmass[i] += log(n*(1-p)/(n-cut+1))
        else:
            # P(X>=cut+1) = P(X>=cut) - (1-p) P(X=cut).
            tails[i] -= exp(logmass[i])*p*(n-cut)/cut
            logmass[i] += log(n*p/cut)
    cut = wanted
    best = max(0., (G-D)*tails[0]-G*tails[1])
    need = D/(D+best)
    for delta in (.8, .9, .95, .99):
        if delta > need and delta not in first:
            first[delta] = n, cut
    if need < 1:
        minimum = min(minimum, (log(need)/n, n))
assert [first[z][0] for z in (.9, .95, .99)] == [811, 448, 197]
print(first)
rate, n = minimum
print('serial critical retention', exp(rate), 'at', n, 'mean lifetime', -1/expm1(rate))
assert 10001*rate < log(D/G)
print('visible-effort bound rules out a better longer batch')
