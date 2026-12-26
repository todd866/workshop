# The grinder

Keeps the worker busy for good on searches for links between domains, at low priority, with rules for what to try next. No agent is needed
for it to carry on. The thesis behind it: different domains (particle masses, the fundamental constants, number theory, oscillators held in
contact) are tied together by one high-dimensional structure that can be programmed. So each family asks one question that would come out
one way if that is so, and the other way if not, and ranks its answer against backdrops. A low p is a lead to think about and prove.

* `grind.py`: the scheduler. Families: `masses` (`masses.py`), `constants` (`../constants/cross.py`), `contact` (`../in_contact`).
* On the worker: `~/.local/state/grind`, user service `grind.service`. `ledger.tsv`: one line for each finished task. `leads.txt`: p below 0.01.
  `update.sh` takes the code from private main and restarts it; results are kept, finished tasks are not run again.
* To add a family: a function that loops for good over its tasks, skips those whose result file exists, and calls `log`.
