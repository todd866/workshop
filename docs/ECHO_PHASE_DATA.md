# Does the yeast timing contrast survive changes in population composition?

Yes, within the observed fields and mother/daughter averages. Even if each time point gets its own least favourable choice of field and group, the time-averaged reporter signal remains higher when glucose is available during osmotic stress. This is a descriptive reanalysis of public aggregate measurements.

## Which comparison?

[Duveau et al., eLife (2024), Figure 7](https://doi.org/10.7554/eLife.88750) already report a larger STL1 promoter response under alternating stresses. The additional question here is how far the measured contrast can move under reweighting. This is a different cohort and design from the [paired yeast study](ECHO_EXCHANGE.md).

The naming can reverse the interpretation. We assign conditions from the media columns. The published labels refer to the two stresses, one of which is glucose deprivation. The file names the phase relation of glucose availability and sorbitol.

| File condition | Glucose during osmotic stress | Stress timing |
|---|---|---|
| Inphase | Present | Alternating (AS) |
| Antiphase | Absent | Simultaneous (IPS) |

The outcome is the supplied mean fractional fluorescence change relative to an initial reference. A difference of 1 is one baseline unit. It is neither a ratio between arms nor a direct assay of kinase activity.

## Calculation

Read the 2,856 field-time rows of panel b and 2,380 of panel c, including control conditions. Keep the two arms above. Align each field at its first ON frame. In the first 100 frames require a passed autofocus flag and a numeric overall mean and both subgroup means. Verify that the subgroup counts sum to the total and reproduce the overall mean to within 10⁻¹⁰. Compare only time offsets represented in both arms.

For each offset compute AS minus IPS in three ways. First average reported field means equally within each arm. Then replace each AS field by the lower of its two subgroup means and each IPS field by the higher, retaining equal field weights. Finally take the lowest observed AS subgroup across all fields and the highest IPS subgroup across all fields. Average the differences equally over offsets. The last quantity bounds all convex reweightings of observed fields and groups, even if weights differ by arm and time. It allows no changes inside subgroup means or to the time weights.

| Period | AS / IPS retained rows | Equal fields | Worst group mix | Worst fields and groups | Positive worst contrasts |
|---|---:|---:|---:|---:|---:|
| 96 min | 471 / 396 | 3.017 | 2.745 | 1.771 | 96/100 |
| 24 min | 383 / 270 | 1.387 | 1.112 | 0.557 | 95/100 |

The bounds are deterministic for the included rows. They are not confidence intervals. Each period has one experiment identifier (87 and 84 respectively), so period and experiment cannot be separated here. Repeated fields and frames are not independent replicates. The authors selected cells with adequate tracking. Missing cells, different baselines and unobserved subgroups could change an interpretation.

## Timing checks and a simpler explanation

Using the same absolute frame indices in both arms gives worst contrasts of 1.771 and 0.560. Including failed-focus rows as a sensitivity check gives 1.771 and 0.556. We also used the first 96 aligned frames and required exactly 48 ON records per field. This leaves all nine fields at 96 minutes and four of seven at 24 minutes. With the focus filter the worst contrasts are 1.777 over 96 common offsets and 0.585 over 94. Including failed-focus rows restores 96 offsets in both and gives 1.777 and 0.579. Recorded valve counts are a check on sampling, not exact chemical exposure.

For a static binary model with glucose G and osmotic input S, let response be a + bG + cS + dGS. With equal occupancy the AS average over (0,0) and (1,1) exceeds the IPS average over (1,0) and (0,1) by d/2. A common additive response predicts zero. A single interaction can give a contrast without memory. The reporter integrates expression over time, and fields can differ. The data therefore motivate a joint-input model while leaving the contribution of history unresolved. A further comparison would match joint input occupancies and change order.

## Reproduce without redistributing data

[Lean](../lean/mathlib/Unification/Signalling/EchoPhaseData.lean) verifies the convex bound and static interaction identity. Run `lake build Unification.Signalling.EchoPhaseData` in lean/mathlib. The [analysis](../checks/verify_echo_phase_data.py) reads decimal measurements as exact fractions. It verifies the archive hash and requires Python 3. Use the [open Figure 7 source archive](https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig7-data1.zip) from the PMC open data collection.

```sh
curl -fsSL 'https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig7-data1.zip' -o fig7.zip
python3 -B checks/verify_echo_phase_data.py fig7.zip
```

The archive contains field summaries for this analysis. It cannot establish that any particular cell retained the preceding pulse.
