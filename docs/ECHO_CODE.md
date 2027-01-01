# How much of the fourth observation must a receiver keep?

A single bit recovers 99.91% of the available reduction in squared prediction error in one noisy channel and 100% in another. This is the value of the **extra** observation given three recent readings. It does not measure the fraction of the entire signal retained.

## A code chosen from past examples

Use the [six-phase signal and unit-variance channels](ECHO_RETURN.md). A sender sees only the fourth lag and sends one label. The receiver knows the three recent readings and the label. There is no extra clock. A fixed encoder has to work across every recent history. This is a one-use prediction problem with side information, related to [coding for computing](https://www.researchgate.net/publication/3080348_Coding_for_computing) and [InfoTheoryLib's graph entropy work](https://www.nerini.org/infotheorylib/docs/InfoTheoryLib/RateDistortion/GraphEntropy.html). We do not infer an asymptotic rate.

For each binary partition, predict the mean target in each observed history and label pair. Choose the partition with lowest empirical squared loss. Search includes constant messages and ignores a global exchange of labels. The candidate sensor alphabet, loss and search procedure are supplied. No target partition is specified.

| Noise amplitude K | No label | Best one bit | Full fourth reading | Minimum symbols for full performance |
|---|---:|---:|---:|---:|
| 3 | 0.807239 | 0.293549 | 0.293071 | 4 |
| 4 | 0.750000 | 0 | 0 | 2 |

These are exact population calculations shown rounded. Searching 64 partitions at K = 3 gives one optimum that groups −4 and −1 together and sends the other label otherwise. The final improvement from retaining the full reading is just 0.000478 per forecast. In units where one unit of loss costs one resource unit, added upkeep above that amount rules out the upgrade even with free setup. At K = 4 the search over 256 partitions finds a perfect separation using the group {−5,−1,3}. This is a message budget. Storage, search, sensing and decoding costs need independent accounting.

## Why four symbols can matter so little

At K = 3 the same recent history (0,−1,0) occurs with four older readings. The optimal predictions for −4, −1, 2 and 5 respectively are 31/17, 5/3, −75/91 and −1. Since they differ, exact performance requires four distinct labels. Giving those four readings separate labels and routing the other readings to the first label attains the full score by enumeration.

For groups of masses x,y and target sums A,B, merging costs (yA−xB)²/[xy(x+y)] in weighted squared error. A small difference between predictions or a rare group makes the penalty small. [Lean](../lean/mathlib/Unification/Signalling/EchoCode.lean) checks this cleared identity and the need for distinct labels given distinct means. The specific means, sufficiency and search results come from [exact enumeration](../checks/verify_echo_code.py).

## When both sides have to learn

Twelve seeded runs per condition draw independent labelled windows with replacement. Ties use the earliest mask and an unseen history and label pair predicts zero. We score on the full distribution. The middle column counts optimal partitions assuming the decoder later learns every conditional mean. The last two columns use only training examples to learn the means.

| K | Examples | Optimal encoders | Learned pair loss | Learned three-reading loss |
|---|---:|---:|---:|---:|
| 3 | 24 | 3/12 | 0.77521 | 1.10616 |
| 3 | 192 | 9/12 | 0.41321 | 0.91386 |
| 3 | 1,536 | 12/12 | 0.31355 | 0.82945 |
| 4 | 24 | 0/12 | 0.53300 | 1.01650 |
| 4 | 192 | 3/12 | 0.12682 | 0.84005 |
| 4 | 1,536 | 12/12 | 0.01019 | 0.76551 |

**Thesis.** A useful record can be cheap to transmit while its interpretation takes repeated exposure. Even a perfect partition leaves errors when a reader has limited experience. These runs use shared labelled examples and exhaustive search. They leave open how two populations acquire compatible conventions from local feedback.

    (cd lean/mathlib && lake build Unification.Signalling.EchoCode)
    python3 -B checks/verify_echo_return.py
    python3 -B checks/verify_echo_code.py
