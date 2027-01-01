# Can surplus itself control a partnership?

A rare reader can gain from a passive response to surplus. In this example it needs no separate mechanism to count the surplus, predict the partner’s schedule or choose whether to pay. The effect is small and sensitive to price.

Keep the [four-tick contest](TRANSFER_PAYER.md), flip probability 1/4 and a resident population that always rematches. Give the focal reader a store that holds four half-units, the level that already permits the earliest next reading. Each excess half-unit independently activates with probability p. Each activation costs c whole units in forgone value. One activation keeps the pair together for the next block. Two cost twice as much and keep the same pair. Unused excess has no effect on the next schedule.

The capacity and the link from activation to continued contact are assumptions. The response to the amount received follows from counting the excess units. Five gives one chance and six gives two. Retention probabilities are p and 2p−p², while expected charges are cp and 2cp.

## What advantage does the second chance buy?

Start with independent uniform schedules. From [the path counts](TRANSFER_PAYER.md), five and six occur for 92 and 36 endpoints per 1152. Keeping the partner instead of rematching then gains 3428/36864 and 5732/36864 respectively in expected next-block gross intake. The larger receipt predicts a partner who will read later.

At c = 1/9 the expected net advantage over letting go, multiplied by 1152 × 36864, is

    92 (3428p − 4096p) + 36 (5732(2p−p²) − 8192p)
    = p (56336 − 206352p).

Every positive p below 56336/206352 pays. The maximum is at half that boundary. A control with one trial per eligible reader at any common probability q has scaled gain −2560q. Even matching the passive contact rate by choosing q = (92p + 36(2p−p²))/128 leaves the control worse off. It avoids duplicate charges but loses the bias towards the more valuable partner.

## Does the effect last?

Now use the stationary rematching population and allow the rare reader to retain repeatedly. Differences below are whole units per block relative to always releasing. The single-trial column uses q = 1/8. The stationary check compares these specific rates.

| Cost per activation | Per unit, p = 1/8 | Single trial | Per unit, p = 1 |
|---|---:|---:|---:|
| 0.11 | +0.00001988 | −0.00006908 | −0.00460332 |
| 1/9 | +0.00000210 | −0.00008210 | −0.00475749 |
| 0.12 | −0.00014014 | −0.00018627 | −0.00599082 |

At fixed p, charges leave the transitions unchanged, so the return is affine in price. The first two positive results therefore cover the intervening interval. An additional maintenance cost of 0.000003 per block would erase the advantage at 1/9.

The [mixed population calculation](TRANSFER_SPILLOVER.md) tests whether the passive response can spread.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferOverflow.lean) checks the scaled curve, sign, completed square, control loss and example rates using the existing payer expressions. The [checker](../checks/verify_transfer_overflow.py) enumerates activation patterns and original paths at 65 probabilities. For the stationary comparison it encloses the resident distribution by the [three-schedule contraction](TRANSFER_PRECHARGE.md). Twice the largest kernel coordinate range bounds contraction in total variation since there are three outcomes and two draws. For each trial bias vector it evaluates expected net intake plus next bias minus current bias in each ordered schedule pair. The smallest and largest residuals, widened by pool uncertainty times bias range, bound average return by [telescoping](TRANSFER_HORIZON.md). Floating point proposes candidates only. The probability and limiting arguments are on paper.

Run `python3 -B checks/verify_transfer_overflow.py` at the root and `lake env lean Unification/Signalling/TransferOverflow.lean` in lean/mathlib with imports built.

**Thesis.** A resource can influence the duration of contact through its own handling. This supplies one possible starting point for interpretation. The original sampling apparatus, independent activation and ability to maintain contact remain given. The calculation leaves fixation and historical origins open.
