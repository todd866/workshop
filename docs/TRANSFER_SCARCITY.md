# When can a stock reading pay for itself?

In both [exchange schedules](TRANSFER_ENVELOPE.md), the most probable individual rule refuses the fourth contact only at the lowest stock level when the mean endpoint fee lies between 2104.245 and 2338.05 score units, inclusive. It can pay a fixed reader cost of 79 units per carrier throughout that interval. Shuffling the fee burdens independently of stocks removes the advantage at every mean price.

## What changed

Keep equal positive logistic sensitivities, symmetric proposals and complete local resolution between challenges. Assume the same physical contact charge consumes a fraction of a separate reserve proportional to 1/x when the starting stock is x. The resulting score burden is K/x per endpoint. This is an assumed valuation of scarcity. No stock moves differently during the first three exchanges. In the control, each endpoint draws its burden independently from the same marginal distribution. In both cases decisions use only the initial stock.

Cancelling an edge saves the initiator its own fee and saves the group both fees. For each x the checker averages the other endpoint's fee over the conditional stock distribution at a distinct seat. Fees add across edges, so only the linear term of the [potential](TRANSFER_REPERTOIRE.md) changes. The quadratic interaction remains fixed.

## How much can the receiver spend?

In the score 22 F, a fixed pre-pooling cost C per reader subtracts (21 × 0.38 + 1) C = 8.98 C. Each local comparison cancels the shared portion and a pure group bears the full cost. Charge the same cost to all 30 conditional rules. The two constants pay zero. A blind independent refusal probability p gives a quadratic a p + b p² with b positive, identical in both environments. Its maximum is at an endpoint.

The constants tie at mean fee 2338.05. There, the lowest-stock rule can spend up to about 119.75 or 122.64 units in the respective schedules before tying a constant. At 90% of that fee the ceilings are 79.91 and 82.80. All pairwise score differences are affine in the fee scale, so strict wins at both endpoints cover the entire interval. At 110%, unconditional refusal beats every conditional rule even with free reading. The same failure occurs at the initial trial K = 10000.

After shuffling, every conditional score is strictly below zero at the constant tie. Its slope lies between the two constant slopes, so it cannot win on either side. The stock still informs the imbalance penalty in this control.

The [copy comparison](TRANSFER_COPIES.md) tests the incremental cost of repeated sensing.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferScarcity.lean) proves the sharp comparison against all rational blind probabilities after clearing denominators. The [exact checker](../checks/verify_transfer_scarcity.py) reconstructs pair probabilities, checks the original constant-fee case, compares all 32 rules and checks the endpoint and slope inequalities. The interval argument uses affinity. Scores measure selection under the specified model. They give no physical energy calibration or mechanism for building the reader.

    python3 -B checks/verify_transfer_scarcity.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferScarcity

**Thesis.** An exchange can pay for a receiver when an accessible cue predicts how much the exchange will cost. This gives a reason to maintain a reader before a sender has evolved a dedicated signal.
