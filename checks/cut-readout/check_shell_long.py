"""Longer runs using the same process and random streams through step 500."""
from collections import Counter
from check_shell_open import run

for seed in range(16):
    pop = run(seed, generations=2000)
    sizes = Counter()
    for (k, i), n in pop.items():
        sizes[k] += n
    assert sum(sizes.values()) == 256
    print(seed, max(sorted(sizes), key=sizes.get), sizes[13], flush=True)
