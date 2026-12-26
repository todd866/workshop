# Anomalies, Testable Predictions, and Warrant Audit

*Honest grading under our research standards: separating **Theorem**, **Testable Prediction**, **Model Demonstration**, **Hypothesis**, and **Speculative Anomaly Lens**. Each row names what is proved, what external input is assumed, the strongest rival explanation, and what observation would reduce confidence or falsify the claim.*

---

## Summary Scorecard

| Candidate Seam | Warrant Class | Current Empirical Status | Where Testable | Verdict |
|---|---|---|---|---|
| **1. Landauer–hysteresis V-curve (`k = m` minimum)** | Conditional theorem + prediction | Consistent with non-equilibrium Landauer microresonator/nanomagnet work | Trapped ions, superconducting qubits, microresonators | **Strongest lab test (NOW)** |
| **2. Silent holds vs. spontaneous collapse heating** | Model demonstration + contrast | Ongoing underground & optomechanical heating bounds constrain CSL/DP | Cantilevers, levitated nanoparticles, germanium detectors | **Clean discriminator** |
| **3. Evolving dark energy (`w₀ > -1`, `wₐ < 0`)** | Ensemble hypothesis | ~2.5–3.2σ multi-probe hints (DESI + SNe + CMB); **not** 5σ | DESI full survey, Euclid, Vera C. Rubin (LSST) | **Plausible ensemble seam** |
| **4. Neutrino oscillations & decoherence heat** | Structural lens (speculative) | Standard 3-flavor PMNS already explains ordinary oscillations | Long-baseline wave-packet decoherence (JUNO, DUNE) | **Analogy, not derivation** |
| **5. Dark matter & `S₈` clustering tension** | Structural lens (speculative) | `Ω_c h² ≈ 0.12`, CMB peaks, and halo profiles **not** derived | Weak lensing + CMB + direct detection | **Conceptual frame only** |

---

## 1. Mesoscopic Landauer–Hysteresis V-Curve *(Strongest Immediate Lab Test)*

- **Anchored Lean theorems:** `S3.landauer_m_bit_erasure`, `S3.dimensional_compression_heat_floor`, `S3.goldilocks_translator_dimension`, `S4.closed_hold_zero_ticks_preserves_state`, `S4.open_hysteresis_cycle_ticks_and_heat`, `S8.ensemble_bridge_heat_scaling`.
- **What is predicted:** When an `m`-bit state is routed across an incompatible basis change using a tunable `k`-bit auxiliary memory (mediator/ancilla) coupled to a thermal bath at temperature `T`:
  1. For `k < m`, minimum dissipation rises linearly with slope `−k_B T ln 2` per missing bit (mandatory erasure floor `(m − k) k_B T ln 2`).
  2. At the **finite Goldilocks dimension `k = m`**, mandatory erasure hits zero and total cost reaches a unique minimum (given any positive per-bit active upkeep `α k_B T ln 2`, `0 < α < 1`).
  3. For `k > m`, expanding the active mediator further yields zero additional erasure savings while raising baseline heat linearly (`+α k_B T ln 2` per extra bit).
  4. Across `N` heterogeneous sites (`m_i > b`), adaptive per-site mediation (`k_i = m_i`) strictly beats fixed crust-width mediation (`k_i = b`) by `∑ (1 − α)(m_i − b) k_B T ln 2`.
- **Required external assumptions:** Valid second-law heat accounting for the bath; well-defined active per-bit maintenance energy `α k_B T ln 2` per cycle. (Note: feedback-assisted / demon-biased non-equilibrium baths can shift the effective baseline below `k_B T ln 2` for individual biased resets, so protocols must account for the full controller/bath energy budget.)
- **Strongest rival:** Standard finite-time Markovian Landauer optimization without mediator-dimensionality scaling.
- **What falsifies it:** A closed, fully accounted isothermal protocol that reliably transfers an `m`-bit uniform state through a `k < m`-bit memory without paying `(m − k) k_B T ln 2` across the combined system + controller bath, OR absence of a positive marginal upkeep cost when actively maintaining unused mediator bits (`k > m`) at fixed fidelity.

---

## 2. Reversible Silent Holds vs. Spontaneous Collapse Heating

- **Anchored Lean theorems:** `S3.reversible_bijection_zero_entropy_change`, `S4.programmable_metatime_decoupling`, `S4.closed_hold_zero_ticks_preserves_state`, `S4.open_hysteresis_cycle_ticks_and_heat`.
- **What is predicted:** A low-dimensional anchor that switches (crossing threshold `θ_lo` or `θ_hi`) and overwrites a bit that its drive cannot predict must release heat (`S4.switch_heat_ge_overwritten`). During isolated, deadband-protected reversible holds (`AllHold`), a system can evolve through arbitrarily many internal unitary steps with **zero** tick count and **zero** mandatory Landauer heat (`ΔH = 0`).
- **Strongest rival:** Objective spontaneous-collapse models (CSL, Diósi–Penrose), which predict continuous, unprompted Brownian/radiation heating even for completely isolated systems with no measurement anchor flipping.
- **What reduces confidence / falsifies:** Positive detection of spontaneous collapse heating in an isolated, anchor-free system whose energy budget cannot be attributed to environmental noise or registration coupling.

---

## 3. Evolving Dark Energy (`w₀ > -1`, `wₐ < 0`) & Cosmological Tensions *(Ensemble Hypothesis)*

- **Anchored Lean theorems:** `S2.bost_connes_hot_cold_transition`, `S6.clausius_iff_einstein_standard`, `S8.ensemble_tick_fraction_heat_density`.
- **How the argument works (and where the assumption sits):**
  1. `S6` proves Jacobson's conditional equivalence `Clausius ⇔ Einstein` with `G_N = 1/(4ħη)` and cosmological term `Λ`.
  2. `S8` proves that mean dissipative heat density `q = (activeCount / N) · b k_B T ln 2` vanishes iff all anchor sites sit in silent reversible holds, increases strictly with active tick fraction, and — **if** linearly coupled into an effective equation of state via `w_eff = -1 + c · q` (`c > 0`) — satisfies `w_eff > -1` whenever any dissipative tick occurs and relaxes toward `w_eff = -1` as active ticks freeze out.
  3. This qualitatively mirrors the direction of recent DESI BAO + Supernova + CMB multi-probe hints favoring `w₀ > -1`, `wₐ < 0` (evolving/weakening dark energy relative to static `Λ`).
- **Explicit caveats and honesty check:**
  - DESI multi-probe deviations sit around `~2.5–3.2σ`, well short of `5σ` discovery, and systematic calibration/dust uncertainties remain active debates.
  - Standard late-time `w₀–wₐ` evolution does **not** resolve the Hubble tension (`H₀`: ~67–68 km/s/Mpc CMB vs. ~73 km/s/Mpc local distance ladder) on its own — resolving `H₀` generally requires early-universe or interacting-sector physics.
  - The linear map `w_eff = -1 + c · q` is a **named phenomenological bridge** (`effectiveEoS`), not derived from a microscopic cosmological action in `S0`–`S8`.
- **Strongest rival:** Static `ΛCDM` (`w = -1`, `wₐ = 0`) plus observational systematics; or standard quintessence scalar fields.
- **What falsifies it:** Next-generation DESI, Euclid, and Vera C. Rubin (LSST) datasets converging tightly onto `w₀ = -1.00`, `wₐ = 0.00` (static cosmological constant), or demonstrating phantom behavior (`w_eff < -1`) at high confidence while dissipative density remains strictly nonnegative (`c q ≥ 0`).

---

## 4. Neutrino Oscillations & Flavor/Mass Basis Incompatibility *(Speculative Structural Lens)*

- **Anchored Lean theorems:** `S2.primeFlow_injective`, `S5.incompatible_low_dim_needs_higher_dim_translator`, `S8.oscillator_projection_incompatibility`.
- **What matches structurally:** Neutrino propagation occurs in the mass eigenbasis (oscillators with distinct frequencies), while detection projects onto the incompatible flavor basis. That is a textbook physical instance of two misaligned low-dimensional projections of a higher-dimensional oscillatory state (`oscillator_projection_incompatibility`).
- **What is NOT claimed:** This framework does **not** derive the three neutrino masses, the PMNS mixing angles, the mass ordering, or sterile neutrinos. Standard 3-flavor quantum mechanics already predicts ordinary neutrino oscillations accurately.
- **Potential future seam:** Long-baseline wave-packet decoherence bounds (e.g., JUNO, DUNE) constrain how much irreversible registration occurs between source and detector. Zero extra heat/decoherence during coherent flight is consistent with `ΔH = 0` reversible evolution; any anomalous baseline-dependent damping beyond standard wave-packet separation would need dedicated modeling.

---

## 5. Dark Matter & the `S₈` Clustering Tension *(Speculative Structural Lens)*

- **Anchored Lean theorems:** `S4.closed_hold_zero_ticks_preserves_state`, `S5.local_network_differential_proper_time`, `S6.clausius_iff_einstein_standard`, `S11.dark_bulk_gravitational_excess`.
- **Quantitative signature & discriminator:** `S11.dark_bulk_gravitational_excess` proves that whenever silent interior bulk modes contribute positive horizon area `δA_dark > 0` with zero additional EM crust ticks, the gravitational-to-luminous area ratio satisfies `R_GL = δA_total / δA_EM = 1 + δA_dark / δA_EM > 1` and grows strictly with `δA_dark` (consistent qualitatively with an uncoupled non-radiating sector, and **predicting persistent null results in direct EM/nuclear recoil dark-matter detectors** if the dark sector truly carries zero EM crust coupling — contrasted with WIMPs/axions).
- **What is NOT claimed:** This is strictly a conditional structural bound. It does **not** derive the cold dark matter relic abundance (`Ω_c h² ≈ 0.12`, `Ω_DM/Ω_b ≈ 5.36 ⇒ R_GL ≈ 6.36`), the CMB acoustic peak ratios, galaxy rotation curves, Bullet Cluster lensing offsets, or the `S₈` weak-lensing tension.
- **Strongest rival:** Standard particulate cold dark matter (WIMPs, axions) in `ΛCDM`.

---

## 6. Fold–Crumple–Heat-Death Mid-Epoch Window *(Thermodynamic Architecture)*

- **Anchored Lean theorems:** `S1.fold_info_eq_zero_iff`, `S9.zero_effort_trapped_at_crust`, `S9.living_dimensional_ingress`, `S11.fold_crumple_relaxation_cycle`, `S11.living_window_requires_mid_epoch_gradient`.
- **What is proved:** An unfolded state (`β = 0`) and a fully relaxed flat-energy heat-death state (`∀ i j, E i = E j`) both carry **zero structural information** (`foldInfo = 0`) and trap active mediator dimensionality at `k = 0`. Structural information and locked energy are strictly positive **only** in the mid-epoch folded phase (`β > 0` with non-degenerate `E`), where sustained gradients fund living dimensional ingress (`k₁ → k₂ ≤ m`, `× 2^Δk` reversible state gain, strict net dissipation savings) while cumulative Landauer heat export grows monotonically with tick count.
- **Falsifiable implication:** Any living or intelligent system deprived of sustained free-energy gradient (`P → 0`) must collapse its active high-dimensional mediation back toward low-dimensional equilibrium.

---

## Recommended Priority Order

1. **Test first (highest signal-to-noise):** The mesoscopic **Goldilocks V-curve** (`S3`, `S4`, `S8`) on an existing trapped-ion, superconducting-qubit, or microresonator Landauer platform.
2. **Watch empirically (no claim yet):** DESI / Euclid / Rubin constraints on `w₀–wₐ` vs. static `ΛCDM`, plus underground spontaneous-collapse heating bounds.
3. **Keep strictly framed as interpretive lenses:** Neutrino mass/flavor origins and dark matter microphysics until explicit quantitative derivations exist.

---

## 7. Sprint Capstone Verification Ledger (Passes 3–39)

All 30 new Lean 4 bridges (**150 headline theorems**, zero custom axioms, strictly `[propext, Classical.choice, Quot.sound]`, or none) plus 3 Lean-free real-data stress-test modules (Passes 37–39) paired with 10 zero-dependency pure-`std` Rust labs (`dark-substrate`, `non3d-physics`, `fold-search`, `dm-landscape`, `ninefourths-seam`, `field-cut-area`, `prime-holder-rigidity`, `meta-time-computer`, `goldilocks-cascade`, `cosmo-ingress`):

| Pass | Lean 4 Bridge (`Hangs/`) | Rust Lab & Experiments | Headline Quantitative Result | Honest Boundary |
|---|---|---|---|---|
| 3 | `CollapsedSubstrate2D.lean` | `dark-substrate` Exps 1–5 | BTFR `0.258` (`R²=0.9995`), Bullet `754.5 kpc` (A) vs `0.0 kpc` (B), Saturn `0.00e0` | Pure Regime B **KILL** on Bullet; unscreened **KILL** on Cassini |
| 4 | `FoldEmergentDarkMatter.lean` | `dark-substrate` Exps 6–7 | `|ΔH/H₀| = 1.87e-4` (64 primes); `a_H(0) = 1.042e-10 m/s²` (0 params) | `β_*(K=3)=1.1059` **calibrated**, not derived |
| 5 | `Non3DPhysics.lean` | `non3d-physics` Exps 1–4 | Bell `2√2` vs LHV `2.0`; 2D vacuum cap `+122.9→+0.16 dec`; Fib YB `2.54e-16` | Neutrino angles/masses & exact `Ω_Λ` **NOT DERIVED** |
| 6–7 | `PartialDimensionAndBraids.lean` | `fold-search` Searches 1–7 | Jones–Temperley–Lieb law rediscovered (`2.44e-15`); composite vs prime locks | Crust subset `5.39` hit rate `9.72%` (**look-elsewhere KILL**); `S₈` prime/pow2 **NULL** |
| 8 | `MisalignedMatter.lean` | `dark-substrate` Exp 8 | `D=24` splits `1,678` dark / `305` baryon / `17` grazing; bulk `1/(D-4)` | `(D, α_crit)` pair & CMB peaks **NOT DERIVED** |
| 9 | `QuantumSecondLaw.lean`, `PageCurveFold.lean` | `non3d-physics` Exps 5–6 | Reeb–Wolf max err `5.55e-16` (`n=25`); `N=10` Haar Page curve err `0.0082` | Friction `κ` & island geometry **NOT DERIVED** |
| 10 | `ExternalFieldEffect.lean` | `dark-substrate` Exp 9 | Embedded DF2/DF4 suppressed toward Newtonian vs isolated twin | **Dragonfly 44** flagged as live `>2σ` tension probe |
| 11 | `TransientDimensionAndPatches.lean` | `dm-landscape` Exps 1–4 | `ln 6` (`1.99`) vs `ln 6.01` (`1.94→2.91`); 8-model tournament (`3/8`); Bullet wake `101.2→617.6 kpc` | Random `S²` patches self-align; cannot explain round halos |
| 12 | `ShellLensingAndRelaxation.lean` | `dm-landscape` Exps 5–7 | Real SPARC `V_flat` (`n=135`, zero-param `a_H(0)` `0.0841 dex`); 2D Bullet map (`240.0 kpc`, `6.54×`) | **Honest NULL** on `T≤5` vs `T≥8` (`z = -0.18`) |
| 13 | `RadialAccelerationAndSeam.lean` | `dm-landscape` Exps 8–9 | Real SPARC RAR (`n=3,082`, `0.1586 dex`, `1.64×` scatter for `T≥8`); `2,048`-patch kick (`8×` faster core) | `f_bulk` crushed to `0.05` at fiducial `ϒ_disk = 0.50` |
| 14 | `AnchorMetricGravitySeam.lean` | `ninefourths-seam` | Closes Win #3 — `10³` lattice `flux_sum = 7.00e-13`, `1/r` `R² = 0.999584`, `max_bind_err = 0.00e0`, unique `(m,d)=(3,3)` K41 hit | Discrete graph Laplacian seam, not full 4D metric derivation |
| 15 | `FieldCutAreaBound.lean` | `field-cut-area` | Srednicki 3D `c_area = 0.2842` (`R² = 0.9989`), modular vac `D = 0.00e0`, 1D Cardy–Calabrese `c_eff = 0.901` | Free scalar lattice regularization, not Type III₁ continuum |
| 16 | `PrimeHolderRigidity.lean` | `prime-holder-rigidity` | Parseval `max err = 0.00106`; `η=0 → 100%` pure vs `η=0.40 → 0.0625`; prime `cond = 0.970–0.984` vs composite `0.00e0` (`m≥4`) | Phenomenological replicator noise parameter `η` |
| 17 | `DimensionalGreenUniversality.lean` | `ninefourths-seam` `dim_green` + `dm-landscape` `sparc_cv_ml` | 2D/3D/4D Green universality (`R² = 0.9999 / 0.9996 / 0.9992`); 170-galaxy matched-grid LOO-CV (`a_H(0)=0.15860`, `1p=0.15851`, `2p=0.15853`) | **Paired `ΔRMS = 0.00004 [-0.00001, 0.00008]` crosses zero**; `f_bulk` degenerates with `ϒ_disk` (`0.95 / 0.10 / 0.00` at `0.30 / 0.50 / 0.70`) |
| 18 | `ProgrammableMetaTime.lean` | `meta-time-computer` | `4,096`-state reversible circuit (`1.000000` fidelity, `0.00e0` drift); `64`-latch hysteresis area `3.0950` (`64/64`); `1,477.3 ops/ln 2` | Idealized zero-decoherence reversible gates |
| 19 | `GoldilocksCascade.lean` | `goldilocks-cascade` | Unique V-curve min `k=8` (`V=2.00`); 4-domain cascade (`0.932` vs `0.318`); monotonic SA-bubble contest | Toy upkeep ratio `α` |
| 20 | `CosmologicalIngress.lean` | `cosmo-ingress` | `a_H(0) = 1.0422e-10 m/s²`; `z=2` boost `ΛCDM 1.320×` vs `w₀–wₐ 1.316×` (`0.45%`); `Δk=12` leverage `315.1×` | Phenomenological `w_eff` coupling |
| 21 | `MultiVelocityBTFR.lean` | `dm-landscape` `sparc_btfr_lelli2019` | Real `BTFR_Lelli2019.mrt` (`153` galaxies): Deming-orthogonal `D_eff` climbs strictly from `Vf (2.150 ± 0.061)` through `Vmax (2.385 ± 0.073)` & HI (`2.238–2.408`) to inner core (`V2eff: 3.094 ± 0.253`, `V2exp: 3.309 ± 0.351`) | Standard baryon-dominated cores + NFW/MOND also yield a radial transition; does not uniquely select a 2D substrate without high-`z` evolution |
| 22 | `ContinuumCutoffApproach.lean` | `field-cut-area` `uv_continuum_limit` | Exact UV counterterm cancellation (`ΔS`, `I(A:B)`, `D`); bare `S(A)` grows `+0.1482` nats (`N=24→60`) while `I(A:B)` drifts `1.14%` & `D` drifts `9.75%` (`N=36→60`) | 1+1D Gaussian lattice continuum limit, not full 3+1D interacting QFT / Type III₁ modular theory |
| 23 | `BostConnesPhase.lean` | `prime-holder-rigidity` `bost_connes_zeta` | First `1,000` primes (`2..7919`): `ln Z_1000(1.05)=2.3981` vs `ln Z_1000(4.00)=0.0791`; `U_1000(1.05)/U_1000(2.00) = 11.71×`; `f_top3 = 22.8%` (`β=1.05`) → `93.6%` (`β=3.00`) | Free bosonic prime gas partition function; does not dynamically derive physical `β` or gravitational coupling from first principles |
| 25 | `DisjointMixtureRigidity.lean` | `prime-holder-rigidity` `disjoint_mixture_beats` | Resolves `PrimeMixtures` disjoint-support question: `200k` samples (`t ∈ [5, 2000]`), `pair_2` `⟨\|S_A-S_B\|²⟩=1.0014` (theory `1.0000`), `10` hits `δ<0.08` all attenuated (`mean \|S_A\|=0.0278`, `max 0.0484`), `18,025` coherent peaks separated (`min δ=0.3791`); `triple_3` `0.6667`, `0` hits, `min δ=0.7104` | Kronecker near-recurrences still approach unit coherence arbitrarily closely as `t_max → ∞`, even though exact `t ≠ 0` alignment is impossible |
| 26 | `Continuum3DCut.lean` | `field-cut-area` `continuum_3d_mutual` | 3+1D concentric shells (`m_phys=0.25`, `T_phys=4.0`, `N_r=16..40`, `l_max=3N_r`): bare `S_3D(A)` grows **`5.52×`** (`5.746→31.691`), while `I_3D(A:B)` drifts **`6.93%`** (`0.404→0.378`) & physical thermal `D_3D` drifts **`14.00%`** (`1.131→0.992`) | Free Gaussian scalar field on a radial lattice; interacting 3+1D QFT & algebraic Type III₁ modular operators remain open |
| 27 | `SurfaceBrightnessRAR.lean` | `dm-landscape` `sparc_sb_profile` | Real SPARC `SBeff` HSB/LSB split (`170 gal`, `85/85`, `med SBeff=82.6 L_☉/pc²`, `3,082 pts`): zero-param `a_H(0)` hits `0.15860 dex` (vs McGaugh `a_0=0.15945`); `Δ(HSB-LSB)=+0.03701 dex` (`z=+1.44`, 95% CI `[-0.01362,+0.08703]`); `s_RAR` climbs `0.533→0.621→0.670→0.787→0.836→1.182` | `n_LSB = 0` above `g_bar/a_H(0) = 1.0` (physical low-SB regime separation); highest bin (`>10`, `n=87`) is bulge-dominated & `M/L`-sensitive |
| 29 | `InteractingFieldCut.lean` | `field-cut-area` `anharmonic_hartree_cut` | Self-consistent `λ φ⁴` Hartree–Fock cut (`m₀=0.08`, `λ=0..8`): fixed-point residual `<8.4e-11`, `m_eff: 0.080→1.105`, 1D `S(A): 0.3979→0.0472`, `D(ρ(λ)‖ρ(0)): 0→12.99`, 3D `c_area: 0.2518→0.1247` (`R² ≥ 0.9904`) | Gaussian variational decoupling only; non-Gaussian 4-point cumulants & critical anomalous dimensions not included |
| 30 | `GalaxyRadialProfile.lean` | `dm-landscape` `sparc_galaxy_radial` | Real SPARC within-galaxy test (`130 gal`, `≥8` pts): `82.3%` rise outward (`mean Δlog10 D=+0.1552 [+0.1212,+0.1857]`), paired `a_H(0)` radial residual tilt `-0.00850 dex` (`z=-0.78`, `[-0.03004,+0.01457]`, crosses zero); `32` bridge gal: `71.9%` steeper inside (`s_out=0.641` vs `s_in=0.694`) | Individual inner-disk slopes carry higher `M/L` noise & fewer points; NFW+baryon feedback profiles also induce outward discrepancy growth |
| 31 | `MicrocanonicalBostConnes.lean` | `prime-holder-rigidity` `microcanonical_bc` | Self-tuned `β*(E)` across `1,000` primes (`2..=7919`, residual `≤6.22e-15`): cooling `E=6.50→0.08→0.04` raises `β*=1.0559→3.7449→4.5438` and collapses active prime dimension `D_eff=exp(H)` **`158.74→2.35→1.93`** (`f_top3: 23.1%→97.5%→99.1%`) | Free bosonic prime gas; microscopic mechanism fixing the initial cosmological energy budget `E` remains open |
| 33 | `ExactAnharmonicCut.lean` | `field-cut-area` `exact_phi4_ed` | Exact two-site `λ φ⁴` Fock ED (`100×100`, `ω=1.0`, `g=1.5`, `λ=0..16`): free limit `S_exact=S_gauss=S_hf=0.1368` (`κ₄=0.0000`), sub-Gaussian `κ₄=-0.0080→-0.0464`, extremality sandwich `S_hf < S_exact < S_gauss` (`S_gauss-S_exact: 0.0000→0.0051`, purity `0.9428→0.9842`, gap `1.0000→1.6903`) | Two-site truncated Fock space (`M=10`); continuum `d ≥ 2` non-Gaussian renormalization & algebraic Type III₁ modular operators remain open |
| 34 | `MatchedAccelerationSplit.lean` | `dm-landscape` `sparc_matched_sb` | Real SPARC matched-acceleration HSB vs. LSB (`med SBeff=82.6 L_☉/pc²`): **W1** (`g/a_H<0.30`, `839/902 pts`, `75/85 gal`) `Δ=+0.05171 dex` (`z=+2.04`, `[+0.00086,+0.09803]`, `RMS 0.1285/0.1974`, `0.65×`, `s_RAR 0.505/0.585`); **W2** (`0.03≤g/a_H≤0.30`, `787/766 pts`, `75/84 gal`) **`Δ=+0.05647 dex`** (`z=+2.20`, `[+0.00811,+0.11187]`, `RMS 0.1263/0.1967`, **`0.64×`**, `s_RAR 0.516/0.654`) | **Honest `2.20σ` tension** — Pass 37 controls confirm `0.05-dex` fine-bin matching **strengthens** it to `+0.07175` (`z=+2.48`), direct distances `f_D≥2` hit **`+0.13957` (`z=+3.53`)**, Hubble-flow `f_D==1` vanishes (`+0.00372`), and OLS/clean `Q==1 & Inc≥45°` weaken `is_hsb` (`z=+1.48/+1.30`) with `Q==1` carrying `+0.09404` (`z=+3.52`) |
| 35 | `HysteresisProgramDepth.lean` | `meta-time-computer` `hysteresis_compiler` | 12-bit (`4,096`-state) Toffoli/Fredkin/CNOT/SWAP compiler: `d ∈ [8, 32, 128, 512, 2048]` stays **`4,096/4,096` bijective** (`0.00e0` drift, `11.5→2954.6 ops/ln 2`); latch sweep `L ∈ [1, 2, 4, 6, 8]` produces exact **`2^L`** distinct perms (`2, 4, 16, 64, 256`) | Idealized zero-decoherence reversible gates; physical error accumulation & finite-time adiabatic friction excluded |
| 37 | *(data stress test; no new Lean)* | `dm-landscape` `sparc_matched_controls` | Real SPARC controls on Pass 34 W2 offset (`0.03–0.30 a_H(0)`): `0.05-dex` fine-bin matching (`Δ log g_bar = +0.0013`) **strengthens** `Δ` to **`+0.07175 dex` (`z = +2.48`, SURVIVES)**; direct distances `f_D ≥ 2` hit **`+0.13957` (`z = +3.53`, SURVIVES)**; Hubble-flow `f_D == 1` **VANISHES** (`+0.00372`, `z = +0.11`); survives `ϒ_disk = 0.30/0.50/0.70` (`+0.0910/+0.0718/+0.0705`) | Covariate OLS (`n = 159`, `R² = 0.124`) **WEAKENS** `is_hsb` (`+0.05431`, `z = +1.48`, CI crosses 0) because `Q == 1` carries `+0.09404` (`z = +3.52`); `Q == 1 & Inc ≥ 45°` weakens to `+0.04544` (`z = +1.30`) |
| 38 | *(data stress test; no new Lean)* | `dm-landscape` `bullet_reckoning` + [`BULLET_CLUSTER.md`](BULLET_CLUSTER.md) | Bradač+ (2006) & Clowe+ (2006) Table 2 at `z = 0.296` (`a_H(z) = 1.212e-10 m/s²`): **NOT SOLVED**. Zero-param core ratios **`2.86×–9.16×`** (`+6.8σ` to `+19.2σ`); ACS `586 kpc` `3.18×` (MOND `3.19×`); lag memory leaves BCGs `3.14×–4.43×` short; `2×` LOS proj leaves BCGs `2.80×–4.58×` short | Crude spherical-aperture method gives upper-end peak ratios; **crucially `a_H(z ≈ 0.3) ≈ MOND a_0`**, so the framework inherits MOND's `~2×` 3D cluster problem (Angus+ 2007, *ApJ* 654, L13) |
| 39 | *(data stress test; no new Lean)* | `dm-landscape` `highz_btfr` | Übler+ (2017) KMOS³ᴰ published summary (`arXiv:1703.04321`): **MIXED / INCONCLUSIVE**. `Δb_bTFR` negative at both epochs (matches `a_H(z)` sign, unlike fixed `a_H(0)=0`), but non-monotonic: `z ~ 0.9` obs `-0.44 ± 0.04` vs `-0.220` (`-4.5σ` comb); `z ~ 2.3` obs `-0.27 ± 0.05` vs `-0.530` (`+4.1σ` comb). Freeman `2.2 R_d` disks baryon-dominated (`1.25–3.35e-10`), both models inside 68% obs bands | Published summary, **NOT** per-galaxy raw data; pressure-support corrections, small baryon-dominated radii, gas scaling relations & ΛCDM degeneracy prevent a clean test of `1.32×` |

### Four Sharp Falsifiable Predictions from This Sprint
1. **High-redshift BTFR boost (`dark-substrate` Exp 7 + `cosmo-ingress` + Pass 39 `highz_btfr`):** Parameter-free `a_H(z) = c H(z) / (2π)` predicts `v_flat(z=2) / v_flat(0) = 1.320×` (`+0.120 dex` above fixed-`a₀` MOND; `1.316×` under `w₀–wₐ`, differing by `0.45%`). **Current status (Pass 39):** comparison against Übler+ (2017) KMOS³ᴰ summaries is **mixed / inconclusive** — the zero-point shift is negative at both epochs (`-0.44` at `z~0.9`, `-0.27` at `z~2.3`), but non-monotonic and measured inside baryon-dominated inner disks (`r = 2.2 R_d`). A clean test requires resolved **outer flat-part** rotation curves at `z ≈ 1.5–2.5`.
2. **Radial `D_eff` profile + high-`z` BTFR joint discriminator (`MultiVelocityBTFR.lean` + `sparc_btfr_lelli2019`):** Outer plateau estimators (`Vf`) must track `D_eff ≈ 2.15` while inner baryon-dominated cores (`V2eff`, `V2exp`) climb to `D_eff ≈ 3.1–3.3`; combining this radial ladder with high-`z` `a_H(z)` scaling breaks degeneracy against static-`a₀` MOND and standard NFW cores.
3. **Field-vs-group UDG External Field Effect (`dark-substrate` Exp 9):** Isolated DF2-mass UDGs must show substantially higher velocity dispersions than group-embedded DF2/DF4; high-dispersion cluster UDGs (Dragonfly 44) constrain the hybrid fraction `f` toward `< 1`.
4. **Mesoscopic Goldilocks V-curve (`S3`/`S4`/`S8` + `QuantumSecondLaw` + `GoldilocksCascade`):** Minimal dissipation at mediator dimension `k = m`, with coherence-restoration heat floor `ΔS_vN / β` and `1/τ` finite-time excess.
