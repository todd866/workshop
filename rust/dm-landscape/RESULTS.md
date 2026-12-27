# `dm-landscape` — Multi-Architecture Discovery Results

Pure-`std` Rust discovery engine with **zero hand-coded scorecards**.
Formal Lean 4 bridges: `TransientDimensionAndPatches.lean`, `ShellLensingAndRelaxation.lean`, `RadialAccelerationAndSeam.lean`.

## 1. Off-Prime `ln(6 + δ)` Transient Dimension & Sync Laws

- Exact `ln 6` @ `T = 25,000`: **`D_eff = 1.99`** (stays 2D forever)
- Detuned `ln 6.01`: `T = 100` → **`1.94`**, `T = 500` → **`2.21`**, `T = 25,000` → **`2.91`**

| Sync Law | Early `D_eff` | Late `D_eff` | Residual `|δ|` | Selects Primes? |
|---|---:|---:|---:|---|
| Unforced drift | 2.230 | 3.002 | 0.0344 | NO (keeps detuning, fills 3D) |
| Linear Kuramoto pull | 2.164 | 2.993 | 0.0248 | NO (locks to arbitrary target) |
| Harmonic-sum lock (settled) | 2.227 | 2.004 | 0.0000 | YES (requires harmonic log-additivity) |
| Harmonic lock + mergers | 2.235 | 2.991 | 0.0222 | PARTIAL (kicks inflate D_eff > 2) |

## 2. Automated 8-Mechanism Scaling Tournament vs. SPARC (149 Galaxies)

Target: `α_DM = 0.520 ± 0.012`, `D_rad = 1.95 ± 0.03`. **`3 / 8` pass both (`≤ 2σ`).**

| Mechanism | Family | `α_DM` | `D_rad` | `z_α` | `z_rad` | Verdict |
|---|---|---:|---:|---:|---:|---|
| Prime-mode saturation (D=2.08) | Oscillator | 0.519 | 1.980 | 0.06 | 1.00 | PASS |
| Gauss 2D boundary (1-1/2) | Geometric 2D | 0.500 | 1.950 | 1.67 | 0.00 | PASS |
| Soft-core 2D Poisson | Cored 2D | 0.500 | 1.992 | 1.67 | 1.39 | PASS |
| Closed S2 membrane shell | Topological 2D | 0.500 | 2.023 | 1.67 | 2.44 | TENSION |
| Emergent Horizon a_H(0) | Horizon-Fold | 0.433 | 2.113 | 7.26 | 5.43 | FAIL |
| NFW CDM abundance-matched | Standard CDM | 0.610 | 1.740 | 7.50 | 7.00 | FAIL |
| Gauss 3D boundary (1-1/3) | Geometric 3D | 0.667 | 3.000 | 12.22 | 35.00 | FAIL |
| High-D linear bulk (5.39x) | Bulk CDM | 1.000 | 2.050 | 40.00 | 3.33 | FAIL |

## 3. Bullet Cluster 6-Architecture Tournament (`N = 400`)

Targets: `M_lens/M_gas ∈ [5.0, 7.5]`, `offset ≥ 120 kpc`, `α_DM = 0.520 ± 0.012`. **`3` pass Bullet, `2` pass joint.**

| Architecture | Family | Offset (kpc) | `M_lens/M_gas` | `α_DM` | Bullet | Joint |
|---|---|---:|---:|---:|---|---|
| Pure Regime B (baryon-pinned) | Pinned 2D | 0.0 | 2.10 | 0.50 | FAIL | FAIL |
| Pure Regime A (2D pockets 5.39x) | Pockets 2D | 389.2 | 6.39 | 1.00 | PASS | FAIL |
| Detached S2 horizon shells | Topological 2D | 358.0 | 5.85 | 0.52 | PASS | PASS |
| Hysteresis-lag wake (tau=600 Myr) | Hysteresis 2D | 617.6 | 2.95 | 0.51 | FAIL | FAIL |
| Hybrid A+B (f_bulk=0.60) | Hybrid | 233.5 | 4.67 | 0.80 | PARTIAL | FAIL |
| Two-component Fold + Sterile Bulk | Multi-D | 342.5 | 6.12 | 0.54 | PASS | PASS |

Hysteresis wake sweep: `τ=50 Myr → 101.2 kpc (M_L/M_g=1.96)` · `τ=150 Myr → 277.8 kpc (M_L/M_g=2.18)` · `τ=300 Myr → 431.1 kpc (M_L/M_g=2.51)` · `τ=600 Myr → 617.6 kpc (M_L/M_g=2.95)` · 

## 4. 2D Patch Orientation & Round-Halo Phase Tournament (`N = 128`)

- Critical differential precession: **`Γ_c ≈ 1.00 J`**
- Critical merger thermal bath: **`T_c ≈ 0.15 J`**

| Mechanism | Mean `S_2` | Ellipticity `e` | Verdict |
|---|---:|---:|---|
| Unchecked Maier-Saupe (control) | 0.928 | 0.603 | FAIL (collapsed) |
| Differential precession (Gamma=8) | 0.080 | 0.052 | PASS (round) |
| Prime-pair frustrated glass | 0.264 | 0.172 | PARTIAL |
| Closed S2 horizon shells | 0.000 | 0.000 | PASS (round) |
| Merger thermal bath (T/J=1.1) | 0.073 | 0.047 | PASS (round) |

## 5. SPARC Morphology & 4-Model Test (REAL SPARC (Lelli+ 2016), `n = 135`)

- Full sample: `β_BTFR = 0.2764 ± 0.0101`, **`D_btfr = 1.809 ± 0.066`**, `α_DM = 0.886`, RMS `0.085 dex`

| Split | Settled `D_btfr` (`n`) | Disturbed `D_btfr` (`n`) | `ΔD` | `z` | Verdict |
|---|---:|---:|---:|---:|---|
| Morphology (T<=5 vs T>=8) | 2.100 ± 0.131 (58) | 2.035 ± 0.325 (47) | -0.064 | -0.18 | NULL (|z| <= 2) |
| Quality/symmetry (Q=1 vs Q>=2) | 1.925 ± 0.051 (87) | 1.712 ± 0.119 (48) | -0.213 | -1.64 | NULL (|z| <= 2) |

| Model | Params | Fitted Values | `RMS (dex)` | Bias (dex) |
|---|---:|---|---:|---:|
| Horizon-Fold a_H(0) (fixed) | 0 | `a_H = 1.042e-10 m/s^2` | 0.0841 | +0.0039 |
| Detached S2 Shell (1-param) | 1 | `a_shell = 1.077e-10 m/s^2` | 0.0840 | +0.0008 |
| Fold + Sterile Bulk (2-param) | 2 | `a = 7.98e-11, f_bulk = 0.50` | 0.0828 | +0.0019 |
| Pure Linear 3D Bulk (control) | 1 | `f_DM = 3.50` | 0.1077 | +0.0059 |

## 6. Full `80 × 48` 2D Bullet Cluster Convergence Maps

| Map | Peak Offset (kpc) | Aperture `M_lens/M_gas` (`R=250`) | Subcluster Ellipticity `e` |
|---|---:|---:|---:|
| Pure Regime B (baryon-pinned) | 20.0 | 2.00 | 0.0627 |
| Detached S2 Horizon Shells | 240.0 | 6.54 | 0.0305 |
| Two-component Fold + Bulk | 240.0 | 6.36 | 0.0341 |

## 7. 512-Patch 3D Spatial Precession Halo (`Ω(r) = v_c / r`)

- No-precession control (`J_0 = 2.5, Ω = 0`): global **`S_2 = 1.000`**

| `J_0` | Inner `2–12 kpc` | Mid `12–28 kpc` | Outer `28–50 kpc` | Global |
|---:|---:|---:|---:|---:|
| 0.2 | 0.077 | 0.056 | 0.035 | 0.032 |
| 0.6 | 0.101 | 0.071 | 0.162 | 0.090 |
| 1.2 | 0.138 | 0.316 | 0.670 | 0.426 |
| 2.5 | 0.417 | 0.924 | 0.986 | 0.855 |

## 8. Full Radial Acceleration Relation (REAL SPARC MassModels (Lelli+ 2016), `n = 3082` pts)

- High-`g` (`g_bar > a_H(0)`): `n = 723` · Low-`g` (`g_bar < 0.2 a_H(0)`): `n = 1530`
- Morphology RAR scatter around `a_H(0)`: settled `T≤5` = **`0.1323 dex`** (`n = 1520`) vs. irregular `T≥8` = **`0.2168 dex`** (`n = 601`)

| Model | Params | Fitted Values | `RMS all` | `RMS high-g` | `RMS low-g` | Bias |
|---|---:|---|---:|---:|---:|---:|
| Horizon-Fold a_H(0) (0-param) | 0 | `a_H = 1.042e-10` | 0.1586 | 0.1452 | 0.1722 | +0.0067 |
| RAR / S2 Shell (1-param) | 1 | `g_dag = 1.085e-10` | 0.1585 | 0.1450 | 0.1724 | +0.0005 |
| Fold + Sterile Bulk (2-param) | 2 | `a = 1.01e-10, f_bulk = 0.05` | 0.1584 | 0.1455 | 0.1721 | +0.0022 |
| Pure Linear 3D Bulk (control) | 1 | `f_DM = 1.75` | 0.2918 | 0.3745 | 0.2942 | -0.0025 |

## 9. 2,048-Patch 3D Spatial Halo & Post-Merger Relaxation (`J_0 = 0.8`)

- Half-life relaxation after tidal alignment kick: inner **`τ_1/2 = 10` steps** vs. outer **`τ_1/2 = 80` steps**

| `J_0` | Inner `2–12 kpc` | Mid `12–28 kpc` | Outer `28–50 kpc` | Global |
|---:|---:|---:|---:|---:|
| 0.2 | 0.028 | 0.023 | 0.034 | 0.012 |
| 0.5 | 0.034 | 0.084 | 0.060 | 0.054 |
| 0.8 | 0.046 | 0.094 | 0.162 | 0.107 |
| 1.2 | 0.141 | 0.300 | 0.485 | 0.350 |
| 1.8 | 0.334 | 0.784 | 0.970 | 0.777 |
| 2.5 | 0.401 | 0.932 | 0.987 | 0.850 |

## 10. SPARC LOO-CV & Stellar M/L Sensitivity (SPARC Lelli+ 2016 (real), `170 gal`, `3082 pts`)

- Pre-`V_flat` Hubble join: **`178`** catalog types, **`3082`** points carrying `T`
- LOO-CV RMS (`ϒ_disk = 0.5`): `a_H(0)` `0.15860`, 1-param `0.15851`, 2-param `Fold+Bulk` `0.15853`
- Paired galaxy-level `ΔRMS (2p - 1p)`: **`0.00004`**, 95% CI `[-0.00001, 0.00008]`, crosses zero: **`true`**

| `ϒ_disk` | `ϒ_bul` | Fitted `f_bulk` | `a_H(0)` RMS | LOO-CV 1p | LOO-CV 2p |
|---:|---:|---:|---:|---:|---:|
| 0.30 | 0.42 | 0.95 | 0.20831 | 0.18086 | 0.17322 |
| 0.50 | 0.70 | 0.10 | 0.15860 | 0.15851 | 0.15853 |
| 0.70 | 0.98 | 0.00 | 0.17401 | 0.16514 | 0.16514 |

## 11. Lelli+ (2019) Multi-Velocity BTFR Dimensionality (BTFR Lelli+ 2019 (real), `153 rows`)

| Velocity | `n` | `β_fwd` | `β_inv` | `β_orth ± σ` | `D_eff ± σ` | `RMS_orth` | `RMS a_H(0)` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Vf` | 123 | 3.486 | 3.754 | 3.739 ± 0.093 | 2.150 ± 0.061 | 0.234 | 0.309 |
| `Vmax` | 153 | 3.222 | 3.467 | 3.444 ± 0.077 | 2.385 ± 0.073 | 0.259 | 0.401 |
| `V2eff` | 142 | 2.904 | 3.133 | 2.955 ± 0.116 | 3.094 ± 0.253 | 0.248 | 0.418 |
| `V2exp` | 148 | 2.791 | 3.083 | 2.866 ± 0.127 | 3.309 ± 0.351 | 0.289 | 0.483 |
| `Wp20/2` | 148 | 3.571 | 3.802 | 3.615 ± 0.086 | 2.238 ± 0.067 | 0.229 | 0.515 |
| `Wm50/2` | 125 | 3.286 | 3.589 | 3.554 ± 0.096 | 2.287 ± 0.079 | 0.267 | 0.442 |
| `Wm50c/2` | 105 | 3.230 | 3.494 | 3.420 ± 0.089 | 2.408 ± 0.086 | 0.245 | 0.415 |

## 12. SPARC HSB vs. LSB Split & Binned MDAR Slope (SPARC_Lelli2016c+MassModels, `170 gal`, `3082 pts`)

- Median `SBeff`: **`82.6 L_☉/pc²`** (`85 HSB` / `85 LSB` galaxies)
- MDAR log10 RMS: zero-param `a_H(0) = 1.042e-10` → **`0.15860 dex`** vs. McGaugh `a_0 = 1.20e-10` → **`0.15945 dex`**
- Per-galaxy residual `Δ(HSB - LSB)`: **`+0.03701 dex`** (`z = +1.44`, 95% CI `[-0.01362, +0.08703]`, crosses zero: **`true`**)

| `g_bar / a_H(0)` | `n_pts` | `n_HSB` | `n_LSB` | `med log10 D` | `s_RAR` | `s_MDAR` |
|---|---:|---:|---:|---:|---:|---:|
| <0.1 | 1118 | 360 | 758 | 0.690 | 0.533 | -0.467 |
| 0.1-0.3 | 623 | 479 | 144 | 0.483 | 0.621 | -0.379 |
| 0.3-1.0 | 618 | 613 | 5 | 0.299 | 0.670 | -0.330 |
| 1.0-3.0 | 387 | 387 | 0 | 0.174 | 0.787 | -0.213 |
| 3.0-10 | 249 | 249 | 0 | 0.049 | 0.836 | -0.164 |
| >10 | 87 | 87 | 0 | 0.007 | 1.182 | +0.182 |

## 13. Within-Galaxy Radial Discrepancy & Bridge-Galaxy Slope (SPARC_Lelli2016c+MassModels, `130 gal`)

- Galaxies with rising outer discrepancy (`Δlog10 D > 0`): **`82.3%`**, mean **`+0.1552 dex`** (`[+0.1212, +0.1857]`)
- Paired `a_H(0)` radial residual tilt (`out - in`): **`-0.00850 dex`** (`z = -0.78`, 95% CI `[-0.03004, +0.01457]`, crosses zero: **`true`**)
- Bridge galaxies (`≥3` pts `<0.7 a_H` & `≥3` pts `>1.3 a_H`): **`n = 32`**, mean `s_outer = 0.641` vs. `s_inner = 0.694` (`Δs = +0.053`, **`71.9%`** steeper inside)


## 14. Matched-Acceleration HSB vs. LSB Invariance (SPARC_Lelli2016c+MassModels, `med SBeff = 82.6`)

| Window | `n_HSB (gal)` | `n_LSB (gal)` | `mean log g_bar` H/L | `Δ(HSB-LSB)` | `z` | 95% CI | `cross0` | `RMS H/L` | `ratio` | `s_RAR H/L` |
|---|---:|---:|---:|---:|---:|---|---|---:|---:|---:|
| `g_bar/a_H(0) < 0.30` | 839 (75) | 902 (85) | -10.96/-11.23 | +0.05171 | +2.04 | `[+0.00086,+0.09803]` | `false` | 0.1285/0.1974 | 0.65 | 0.505/0.585 |
| `0.03 <= g_bar/a_H(0) <= 0.30` | 787 (75) | 766 (84) | -10.91/-11.16 | +0.05647 | +2.20 | `[+0.00811,+0.11187]` | `false` | 0.1263/0.1967 | 0.64 | 0.516/0.654 |

## 15. Controls for the Pass 34 HSB vs. LSB Offset (`W2: 0.03–0.30 a_H(0)`)

- Unbinned W2 baseline: **`Δ = +0.06805 dex`**, `mean log g_bar` shift = **`+0.247 dex`** (`med SBeff = 82.6`)

| Control | `n_HSB (gal)` | `n_LSB (gal)` | `Δ(HSB-LSB)` | `SE` | `z` | 95% CI | `cross0` | `Δ log g_bar` | Verdict |
|---|---:|---:|---:|---:|---:|---|---|---:|---|
| Fine-bin W2 (0.05 dex) | 787 (75) | 766 (84) | +0.07175 | 0.02890 | +2.48 | `[+0.01978,+0.13209]` | `false` | +0.0013 | **SURVIVES** |
| Q==1 & Inc>=45 deg | 487 (47) | 354 (32) | +0.04544 | 0.03493 | +1.30 | `[-0.01806,+0.10970]` | `true` | +0.0001 | **WEAKENS** |
| Direct dist (f_D>=2) | 344 (33) | 354 (34) | +0.13957 | 0.03950 | +3.53 | `[+0.05870,+0.21735]` | `false` | +0.0005 | **SURVIVES** |
| Hubble-flow (f_D==1) | 443 (42) | 412 (50) | +0.00372 | 0.03484 | +0.11 | `[-0.06656,+0.07426]` | `true` | +0.0020 | **VANISHES** |
| Upsilon_disk = 0.30 | 1000 (77) | 700 (80) | +0.09096 | 0.03027 | +3.00 | `[+0.02967,+0.14506]` | `false` | +0.0005 | **SURVIVES** |
| Upsilon_disk = 0.50 | 787 (75) | 766 (84) | +0.07175 | 0.02977 | +2.41 | `[+0.01535,+0.13494]` | `false` | +0.0013 | **SURVIVES** |
| Upsilon_disk = 0.70 | 670 (70) | 797 (84) | +0.07046 | 0.02763 | +2.55 | `[+0.01609,+0.12655]` | `false` | +0.0012 | **SURVIVES** |

Covariate OLS (`n = 159` galaxies, `R² = 0.124`): `is_hsb` = **`+0.05431 ± 0.03678`** (`z = +1.48`, 95% CI `[-0.03932,+0.14363]`, `crosses_zero = true`)

| Term | `β` | `SE` | `z` |
|---|---:|---:|---:|
| `intercept` | -0.05562 | 0.05042 | -1.10 |
| `is_hsb` | +0.05431 | 0.03678 | +1.48 |
| `log10(MHI/L)` | +0.00314 | 0.03216 | +0.10 |
| `Inc_deg` | -0.00086 | 0.00074 | -1.17 |
| `Q==1` | +0.09404 | 0.02673 | +3.52 |
| `f_D==1` | +0.02570 | 0.02714 | +0.95 |

## 16. Bullet Cluster Quantitative Aperture Reckoning (`z = 0.296`, `a_H(z) = 1.212e-10 m/s²`)

- Primary sources: Bradač+ (2006, `astro-ph/0608408`) elliptical apertures + Clowe+ (2006, `astro-ph/0608407`) Table 2 `M_*/M_X` ratios.
- Full ACS field MOND benchmark `M_obs/M_pred`: **`3.19×`** (reproduces classic ~2× cluster shortfall).
- Zero-parameter core-peak `M_obs/M_pred` range: **`2.86×` to `9.16×`** (`passes_all_4_1sigma = false`).

| Aperture | `R_eff` (kpc) | `M_b` (`10¹³`) | `M_obs` (`10¹³`) | `g_bar` | `a_H(z)` pred (ratio, `σ`) | MOND ratio | Lag ratio | Proj `2×` ratio |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| Main (S cD) | 176.8 | 1.54 | 16.30 ± 0.90 | 6.86e-11 | 2.91 (**5.60×**, +14.9`σ`) | 5.62× | 3.14× | 2.80× |
| Main (gas peak) | 176.8 | 2.07 | 10.80 ± 0.60 | 9.23e-11 | 3.56 (**3.04×**, +12.1`σ`) | 3.05× | 3.04× | 1.52× |
| Sub (BCG) | 80.0 | 0.22 | 4.30 ± 0.20 | 4.76e-11 | 0.47 (**9.16×**, +19.2`σ`) | 9.19× | 4.43× | 4.58× |
| Sub (gas peak) | 80.0 | 0.43 | 2.10 ± 0.20 | 9.34e-11 | 0.73 (**2.86×**, +6.8`σ`) | 2.87× | 2.86× | 1.43× |
| ACS field (total) | 586.1 | 14.30 | 91.00 ± 10.00 | 5.80e-11 | 28.63 (**3.18×**, +6.2`σ`) | 3.19× | 3.18× | 1.59× |

## 17. High-Redshift BTFR &amp; Median-Disk Test (Ubler+ 2017 KMOS3D published summary (arXiv:1703.04321, NOT per-galaxy raw data))

- **Verdict: MIXED / INCONCLUSIVE (negative sign matches a_H(z), non-monotonic magnitude does not track H(z))**
- Comparison against a **published summary**, not per-galaxy raw data. Caveats: pressure-support corrections, inner baryon-dominated radii (`g_bar >> a_H`), gas masses from scaling relations, and ΛCDM also predicting faster rotation at high `z`.

| `z` | `n` | Obs `Δb_bTFR` (sTFR) | `a_H(z)` pred | `a_H(0)` pred | `a_H(z)` `σ` (q / comb) | `a_H(0)` `σ` (q / comb) |
|---:|---:|---|---:|---:|---|---|
| 0.9 | 65 | `-0.44 ± 0.04` (`-0.44`) | `-0.220` | `+0.000` | -5.5`σ` / -4.5`σ` | -11.0`σ` / -9.1`σ` |
| 2.3 | 46 | `-0.27 ± 0.05` (`-0.42`) | `-0.530` | `+0.000` | +5.2`σ` / +4.1`σ` | -5.4`σ` / -4.3`σ` |

| `z` | `log M_bar` | `R_e` (`2.2 R_d`) | `g_bar` | Obs `v_circ,max` [68%] | `a_H(z)` `v_c` [±0.2 dex] | `a_H(0)` `v_c` [±0.2 dex] |
|---:|---:|---|---:|---|---|---|
| 0.9 | 10.62 | 4.8 (6.29 kpc) | 1.25e-10 | **239** [167–314] | 206 [177–242] | 191 [162–227] |
| 1.5 | 10.97 | 4.9 (6.42 kpc) | 2.68e-10 | **263** [181–348] | 286 [243–339] | 258 [216–312] |
| 2.3 | 10.89 | 4.0 (5.24 kpc) | 3.35e-10 | **260** [175–315] | 295 [252–349] | 255 [212–310] |

## Figures

- `figures/fig1_transient_dimension_primes.svg`
- `figures/fig2_scaling_law_tournament.svg`
- `figures/fig3_bullet_cluster_architectures.svg`
- `figures/fig4_patch_alignment_phase.svg`
- `figures/fig5_sparc_real_morphology.svg`
- `figures/fig6_bullet_2d_convergence.svg`
- `figures/fig7_patch_halo_3d_profile.svg`
- `figures/fig8_sparc_rar_full.svg`
- `figures/fig9_merger_relaxation_2048.svg`
- `figures/fig10_sparc_loocv_ml.svg`
- `figures/fig11_btfr_lelli2019_velocities.svg`
- `figures/fig12_sparc_sb_mdar.svg`
- `figures/fig13_sparc_galaxy_radial.svg`
- `figures/fig14_sparc_matched_sb.svg`
- `figures/fig15_sparc_sb_controls.svg`
- `figures/fig16_bullet_reckoning.svg`
- `figures/fig17_highz_btfr.svg`

## 18. Real SPARC External Field Effect (Chae+ 2020), `f_D` Decomposition & 5 UDGs/dSphs (Pass 41)

- Source: **real SPARC + Chae+2020 (arXiv:2009.11525)** (`153/153` exact SPARC name matches; Chae+ 2020 Eq. 5 analytic AQUAL EFE).
- SPARC EFE verdict: **NEGATIVE TREND (CI crosses zero)**
- UDG/dSph verdict: **ISOLATED & EFE BOTH IN TENSION** (`chi2` over 5 primary systems: Newt **`162.9`**, Isolated `a_H(0)` **`72.8`**, EFE `a_H(0)` **`155.7`**)

| Window | `n_gal` (`n_pts`) | `Δ(Q4−Q1)` (dex) | `z` | 95% CI | EFE sign? |
|---|---:|---:|---:|---|---|
| g_bar < 0.30 a_H(0) | 143 (1607) | `-0.03315` | `-1.01` | `[-0.09713, +0.03171]` | `false` |
| g_bar < 0.10 a_H(0) | 111 (1004) | `-0.06784` | `-1.51` | `[-0.15191, +0.02119]` | `false` |

**g_bar < 0.30 a_H(0) quartiles:**
| Quartile | `e_env` range (mean) | `n_gal` (`n_pts`) | mean resid (dex) | SE | RMS |
|---|---|---:|---:|---:|---:|
| Q1 (most isol) | `0.011–0.026` (`0.021`) | 35 (382) | `+0.00735` | `0.01657` | `0.1200` |
| Q2 | `0.027–0.033` (`0.031`) | 36 (429) | `-0.01947` | `0.02519` | `0.1637` |
| Q3 | `0.033–0.038` (`0.036`) | 36 (425) | `+0.05147` | `0.02283` | `0.1498` |
| Q4 (strongest) | `0.038–0.057` (`0.044`) | 36 (371) | `-0.02580` | `0.02694` | `0.1577` |

**g_bar < 0.10 a_H(0) quartiles:**
| Quartile | `e_env` range (mean) | `n_gal` (`n_pts`) | mean resid (dex) | SE | RMS |
|---|---|---:|---:|---:|---:|
| Q1 (most isol) | `0.011–0.026` (`0.020`) | 27 (213) | `+0.01669` | `0.01997` | `0.1240` |
| Q2 | `0.026–0.033` (`0.030`) | 28 (329) | `-0.03193` | `0.02826` | `0.1642` |
| Q3 | `0.033–0.037` (`0.035`) | 28 (262) | `+0.05800` | `0.02910` | `0.1590` |
| Q4 (strongest) | `0.038–0.057` (`0.043`) | 28 (200) | `-0.05115` | `0.03903` | `0.1795` |

### Pass 37 `f_D` Decomposition inside W2 (`0.03–0.30 a_H(0)`)

| Stratum | HSB/LSB gal (pts) | mean `e_env` | `Δ(HSB−LSB)` (dex) | `z` | 95% CI | crosses 0? |
|---|---|---:|---:|---:|---|---|
| f_D==1 (Hubble flow) | 43/38 (468/332) | `0.0304` | `+0.04560` | `+1.30` | `[-0.02313, +0.11486]` | `true` |
| f_D==2 (TRGB direct) | 15/21 (180/219) | `0.0332` | `+0.12408` | `+2.85` | `[+0.04091, +0.21466]` | `false` |
| f_D==4 (Ursa Major) | 13/8 (107/74) | `0.0420` | `-0.02480` | `-0.66` | `[-0.09520, +0.05542]` | `true` |
| f_D>=2 (all direct) | 32/29 (338/293) | `0.0358` | `+0.08493` | `+2.66` | `[+0.02409, +0.14646]` | `false` |

### Extended Per-Galaxy OLS (`n = 142`, `R² = 0.0953`)

| Predictor | `β` | SE | `z` |
|---|---:|---:|---:|
| `intercept` | `-0.13116` | `0.16049` | `-0.82` |
| `is_hsb` | `+0.06124` | `0.03450` | `+1.77` |
| `log10(MHI/L)` | `+0.00937` | `0.02999` | `+0.31` |
| `Inc(deg)` | `-0.00035` | `0.00078` | `-0.46` |
| `Q==1` | `+0.05683` | `0.02539` | `+2.24` |
| `f_D==1(Hubble)` | `+0.02767` | `0.02839` | `+0.97` |
| `f_D==4(UMa)` | `+0.02316` | `0.04053` | `+0.57` |
| `log10(e_env)` | `-0.04095` | `0.09841` | `-0.42` |

### 5 Real UDGs & Diffuse Dwarfs (Prediction 3, Wolf 2010 Estimator)

| System (ref) | `e_ext` | `σ_obs` (km/s) | Newt (`z`) | Isolated `a_H(0)` (`z`) | EFE `a_H(0)` (`z`) | M/L `[0.5–1.5×]` |
|---|---:|---:|---:|---:|---:|---|
| NGC1052-DF2 (host 80 kpc) *(alt host)* (`1901.03711`) | `0.156` | `8.50 ± 2.70` | `7.29` (`-0.4σ`) | `20.48` (`+4.4σ`) | `13.52` (`+1.9σ`) | `9.86–16.14` |
| NGC1052-DF2 (TRGB 22.1 Mpc) (`2104.03319`) | `0.006` | `8.50 ± 2.70` | `7.66` (`-0.3σ`) | `21.52` (`+4.8σ`) | `21.09` (`+4.7σ`) | `17.40–23.61` |
| NGC1052-DF4 (host 165 kpc) (`1901.05973`) | `0.075` | `4.20 ± 3.30` | `7.31` (`+0.9σ`) | `19.16` (`+4.5σ`) | `15.68` (`+3.5σ`) | `12.01–18.18` |
| Dragonfly 44 (Coma) (`1904.04838`) | `0.413` | `33.00 ± 3.00` | `6.43` (`-8.9σ`) | `22.39` (`-3.5σ`) | `9.06` (`-8.0σ`) | `6.42–11.06` |
| Crater II (MW dSph) (`1612.06398`) | `0.128` | `2.70 ± 0.30` | `0.39` (`-7.7σ`) | `3.91` (`+4.0σ`) | `0.84` (`-6.2σ`) | `0.59–1.03` |
| Antlia II (MW dSph) (`1811.04082`) | `0.114` | `5.71 ± 1.08` | `0.40` (`-4.9σ`) | `5.11` (`-0.6σ`) | `0.91` (`-4.4σ`) | `0.65–1.12` |

- `figures/fig18_sparc_efe_udg.svg`

## 19. Per-Galaxy High-Redshift Rotation Curves (`z = 0.81–4.77`, `n = 25`, Pass 42)

- Primary sources: Di Teodoro+ 2016 (`arXiv:1602.04942`, `n = 18` at `z ~ 0.9`), Rizzo+ 2020/2021 (`arXiv:2009.01251`, `2102.05671`, `n = 6`), Lelli+ 2021 (`arXiv:2102.05957`, `ALESS 073.1`).
- Accelerations (Planck 2018): `a_H(0) = 1.042e-10`, `a_Lambda = 8.626e-11`, predicted `V/V(z=0)` at `z=0.9`: **`1.140×`** vs obs med `1.265×` (`M*`) / `1.134×` (`+0.55 M*` gas); at `z=4.5`: **`1.641×`** vs obs med `1.826×`.
- Verdict: **a_H(z) FLOOR VIOLATED (FAVORS FIXED a_H(0)/a_Lambda OR COMPACT BARYONS)**

### Asymptotic BTFR Floor Test (`V_floor = (G M_bar a)^{1/4}`)

| Sample | Model | `n` | mean `Δ log10 V` | RMS (dex) | `χ²/dof` | `>1σ` below | `>2σ` below |
|---|---|---:|---:|---:|---:|---:|---:|
| z~0.9 (M* only, n=18) | `a_H(z)` | 18 | `+0.0523` | `0.0523` | `1.07` | 0 | 0 |
| z~0.9 (M* only, n=18) | `a_H(0)` | 18 | `+0.1084` | `0.1061` | `4.11` | 0 | 0 |
| z~0.9 (M* only, n=18) | `a_Lambda` | 18 | `+0.1290` | `0.1263` | `5.76` | 0 | 0 |
| z~0.9 (M*+0.55M* gas) | `a_H(z)` | 18 | `+0.0033` | `0.0223` | `0.10` | 0 | 0 |
| z~0.9 (M*+0.55M* gas) | `a_H(0)` | 18 | `+0.0596` | `0.0604` | `0.87` | 0 | 0 |
| z~0.9 (M*+0.55M* gas) | `a_Lambda` | 18 | `+0.0802` | `0.0799` | `1.49` | 0 | 0 |
| z~4.5 ALMA (M_bar, n=7) | `a_H(z)` | 7 | `+0.0806` | `0.0874` | `71.70` | 2 | 2 |
| z~4.5 ALMA (M_bar, n=7) | `a_H(0)` | 7 | `+0.2912` | `0.2584` | `628.11` | 0 | 0 |
| z~4.5 ALMA (M_bar, n=7) | `a_Lambda` | 7 | `+0.3118` | `0.2780` | `716.03` | 0 | 0 |

### Finite-Radius Compact-Disk RAR Test (`z = 4.23–4.77`, `R = 2.2 R_bar`)

| Galaxy | `z` | `log M_bar` | `R_bar` | `V_obs` | `V_fl(aHz)` | `V_fl(aH0)` | `V_fl(aL)` | `g/a_H(z)` | `V_Newt` | `V_RAR(aHz)` | `V_RAR(aH0)` | `z_fl` | Regime |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| SPT0113-46 | `4.23` | `11.04` | `2.20` | `358±3` | `319` | `197` | `188` | `0.93` | `313` | `398` | `326` | `+5.0σ` | low-g test |
| SPT0345-47 | `4.29` | `10.60` | `0.64` | `280±25` | `248` | `153` | `146` | `3.92` | `350` | `376` | `351` | `+1.2σ` | baryon-dom |
| SPT0441-46 | `4.48` | `10.51` | `0.35` | `342±4` | `238` | `145` | `138` | `9.96` | `423` | `432` | `423` | `+19.0σ` | baryon-dom |
| SPT2146-55 | `4.57` | `10.34` | `1.30` | `194±7` | `218` | `132` | `126` | `0.48` | `182` | `257` | `197` | `-2.8σ` | low-g test |
| SPT2132-58 | `4.77` | `10.59` | `2.50` | `196±14` | `255` | `152` | `145` | `0.22` | `175` | `285` | `204` | `-3.9σ` | low-g test |
| SPT0418-47 | `4.23` | `10.40` | `0.75` | `259±1` | `220` | `136` | `130` | `1.82` | `255` | `297` | `259` | `+11.3σ` | low-g test |
| ALESS073.1 | `4.75` | `10.72` | `0.79` | `309±56` | `274` | `164` | `156` | `2.96` | `359` | `396` | `360` | `+0.7σ` | baryon-dom |

- `figures/fig19_highz_per_galaxy.svg`
