"""Compare independent local decisions with one shared assignment."""
from fractions import Fraction as F

z = F(41801, 640000)
mixed = 1-z/2


def policy(cap, roles):
    # First-success time at a single enabled contact.
    attempts = sum(F(i, 2**i) for i in range(1, cap+1)) + F(cap, 2**cap)
    success = 1-F(1, 2**cap)
    assert attempts == 2*success
    mean = connected = 0
    marginal = [0]*4
    assert sum(roles.values()) == 1
    for enabled, mass in roles.items():
        mean += mass*enabled.bit_count()*attempts
        for held in range(16):
            if held & ~enabled:
                continue
            p = mass*success**held.bit_count()*(1-success)**((enabled ^ held).bit_count())
            if held.bit_count() >= 3:
                connected += p
            for i in range(4):
                if (held >> i) & 1:
                    marginal[i] += p
    return mean, connected, marginal


def margin(packet, policy_result):
    cost, r, _ = policy_result
    p = (1-r*(1-z))/(2-r*(2-z))
    harvest = 1-z*(1-p)
    return packet*(1-mixed/harvest)-cost


joint = {15 ^ (1 << i): F(1, 4) for i in range(4)}
solo = {mask: F(3**mask.bit_count(), 256) for mask in range(16)}
for cap in range(1, 41):
    shared = policy(cap, joint)
    independent = policy(cap, solo)
    symmetric = policy(cap, {15: F(1)})
    assert shared[0] == independent[0] and shared[2] == independent[2]
    assert (shared[1] > independent[1]) == (cap >= 2)
    assert margin(244, independent) < 0 and margin(244, symmetric) < 0
    if cap == 9:
        assert margin(245, symmetric) > 0
    if cap == 16:
        assert 0 < margin(184, shared) < F(1, 1000)
        assert margin(200, shared) > F(1, 2)
        for result in (shared, independent):
            print('Cost, connectivity, fee ceiling at 200:',
                  *map(float, (result[0], result[1], margin(200, result))))
