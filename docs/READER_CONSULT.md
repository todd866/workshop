# When does an accidental cue become a paid signal?

Two readers begin by choosing partners separately. Neither pays to send or listen. If one can occasionally see the other's flag, listening may pay first. That changes what the other reader can gain by making its flag more visible.

## Two private choices and two parcels

Give each reader one parcel from its own choice, useful exactly when the choice is correct. Swap the two parcels with probability s after the choices. Each member still gets one parcel. The other member's success now matters to it with weight s, and its own success with weight r = 1−s. This supplies a reason to care about the other's decision without paying for agreement.

Use the [common environmental history](READER_OVERLAP.md) with private observations, 100 transfers and two original readers. Both detect 1111. Each makes its own [partner choice](SHARED_READER.md) against original candidates. Study one direction of communication, holding the sender's own choice fixed. The other direction has the same calculation when the roles are reversed. Each direction uses the original flags, before consultation.

A positive flag is incidentally visible with probability l. The sender may also pay to make a message visible with certainty on either flag value, paying even if the flag would have been visible anyway. A receiver can use any Boolean function of its own flag and the visible message. A table that depends on the message pays a listening charge. Prices are illustrative fractions of a useful parcel, 10⁻⁸ per active message and 4 × 10⁻¹³ per listening encounter.

## What the search selects

The [exact replay](../checks/verify_reader_consult.py) tries all four sending tables and sixteen receiving tables. One role at a time can change to any strictly better table. The initial receiver uses its own flag. Each row gives the only reachable endpoint from that start.

| Incidental visibility | Swap chance | Outcome |
| ---: | ---: | --- |
| 0 | 1/4 | Neither pays |
| 1/2 | 1/4 | Sender pays on a positive flag. Receiver uses either positive flag. |
| 1 | 1/4 | Receiver listens. Sender spends nothing. |
| 1/2 | 0 | Receiver listens. Sender spends nothing. |
| 1/2 | 1/2 | Neither pays |

At zero visibility the active pair is also stable. Neither reader can get there by improving alone. At half visibility and a quarter chance of exchange, the active pair is the unique stable state among all 64. Equal sharing can block entry because listening then earns too little for the receiver.

## Why the route opens

Let G be the improvement in correct choice probability from using either positive flag with full visibility. Only the event own flag empty, other flag raised changes the original response. Its probability difference between the two environments times the candidate contrast divided by four gives G ≈ 1.55815 × 10⁻¹². Let L be the listening charge and S the active message price times the sender's positive probability.

Listening first pays when r l G > L. Once the receiver listens, active positive reporting pays when s (1−l) G > S. For positive shares and gain, this two-step route exists precisely when

    s L + r S < s r G.

At s = 1/4 the open interval for l runs from about 0.342286 to 0.713738. These boundaries describe this route. The exhaustive endpoint comparisons cover the five rows above.

For decision value V and current costs A and B, the potential s r V − r A − s B changes by r times the sender's gain or s times the receiver's gain. With positive shares every strict improvement raises it, so a finite table search must terminate. At zero exchange the replay directly explores reachable states.

[Lean](../lean/mathlib/Unification/Signalling/ReaderConsult.lean) checks both change identities, the necessary budget inequality and the midpoint witness given its defining equation. The replay computes exact rational probabilities and compares unilateral alternatives. It supplies the exchange process, incidental channel and table space. It does not show that exchange itself evolves or that finite populations fix a rule.

[Diggle and colleagues](https://pubmed.ncbi.nlm.nih.gov/17360270/) distinguish an incidental cue from signalling in microbial communication. Here the distinction has an explicit test. Hold receiver behaviour fixed and ask whether paying to produce the message benefits the sender. The example gives no estimate of microbial costs or rates.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderConsult)
    python3 -B checks/verify_reader_consult.py
