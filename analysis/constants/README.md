# Do relations of many prime modes land on the numbers of physics?

* `match.py`: every dimensionless constant in CODATA 2022 against log(a/b) / log(c/d). Primes gave 3 matches with a luck count below 0.05;
  six backdrops of numbers moved off the primes gave 4, 2, 0, 2, 3, 2. Nothing beyond luck.
* `cross.py`: six fundamental numbers (1/alpha, the proton, muon and tau masses over the electron's, m_n/m_p, the weak mixing angle) against
  six forms taken from the Lean results, none with a fitted real number, each scored against 500 backdrops. Held out: the form is chosen on
  five numbers and judged on the sixth.
* `forever.sh`: runs `cross.py` round after round on the worker (more primes, then new backdrops) and extends the in-contact search; a
  user service restarts it. Held-out p below 0.01 is written to `leads.txt`.

A lead is something to look at and prove, not a result. The forms are few and fixed in advance on purpose: a larger search finds better-looking
matches for every set of numbers alike.
