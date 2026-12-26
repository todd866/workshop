# The Bullet Cluster Reckoning

**Plain-language verdict: Not solved.** A zero-parameter version of the framework fails at every published lensing peak in the Bullet Cluster (`1E 0657-558`, `z = 0.296`) by **`2.86×` to `9.16×` (`+6.8σ` to `+19.2σ`)**. It also gets the wrong spatial peak unless you add a separate collisionless or lag-memory component — and even then the amplitude stays short by **`3.14×` to `4.43×`** at the galaxy peaks.

---

## 1. What We Tested

We evaluated the framework's own parameter-free acceleration law,

$$M_{\text{pred}} = M_b \cdot D\!\left(\frac{g_{\text{bar}}}{a_H(z)}\right), \qquad D(x) = \frac{1}{1 - e^{-\sqrt{x}}},$$

at the Bullet Cluster's redshift `z = 0.296` (flat ΛCDM, `Ω_m = 0.30, Ω_Λ = 0.70`, giving `E(z) = 1.16320` and **`a_H(z) = 1.212 × 10⁻¹⁰ m s⁻²`**). We compared it directly against two primary-source published tables:

1. **Bradač et al. (2006)**, *ApJ* 652, 937 (`astro-ph/0608408`), elliptical-aperture X-ray gas mass and strong+weak lensing total mass at all four cluster/subcluster peaks plus the full `1300 × 830 kpc` ACS rectangle (`R_eff = 586.1 kpc`).
2. **Clowe et al. (2006)**, *ApJL* 648, L109 (`astro-ph/0608407`), Table 2 (`100 kpc` circular apertures), used for the exact measured `M_* / M_X` ratios at each component and as the spatial convergence check.

To verify the implementation, we benchmarked the exact same code with standard MOND (`a_0 = 1.20 × 10⁻¹⁰ m s⁻²`). On the `586 kpc` ACS rectangle it gives a `3.19×` shortfall. As an **illustration only** (using the ACS-field lensing mass rather than a true `1 Mpc` mass measurement), placing the same baryonic mass at `R = 1 Mpc` lowers `g_bar` and brings the ratio down to `~2.1×`.

Crucially, at `z = 0.296`, **`a_H(z) = 1.212 × 10⁻¹⁰ m s⁻²` is numerically almost identical to MOND's `a_0 = 1.20 × 10⁻¹⁰ m s⁻²`**. On galaxy clusters, therefore, this framework reduces to MOND numerically and inherits MOND's well-known cluster mass problem. That conclusion does not depend on the approximations below.

## 1b. How Crude This Test Is

This calculation is a quick aperture estimate, **not** a full 3D lensing inversion:

- Projected 2D aperture masses are plugged into a spherical formula (`g_bar = G M_b / R_eff²`) as if they were enclosed 3D masses.
- Baryons along the line of sight outside each aperture and the main cluster's external gravitational field acting on the subcluster are ignored.
- Consequently, the per-peak shortfall ratios (`2.86×–9.16×`), especially the Sub BCG's `9.16×`, are **upper-end estimates** rather than precision measurements.

Full 3D MOND modelling of the Bullet Cluster in the literature — notably **Angus, Shan, Zhao & Famaey (2007)**, *ApJ* 654, L13–L16 (*"On the Proof of Dark Matter, the Law of Gravity, and the Mass of Neutrinos"*) — still leaves an overall shortfall of roughly **`2×`** and requires an additional collisionless mass component (such as eV-scale neutrinos or unseen baryons). The verdict **"not solved"** therefore stands.

---

## 2. Numbers

Reproduced by `rust/dm-landscape/src/bullet_reckoning.rs` (`fig16_bullet_reckoning.svg`):

| Aperture | `R_eff` (kpc) | `M_b` (`10¹³ M_☉`) | `M_obs` (`10¹³ M_☉`) | `a_H(z)` pred (ratio, `σ`) | MOND ratio | Lag memory ratio | `2×` LOS proj ratio |
|---|---:|---:|---:|---|---:|---:|---:|
| Main (S cD) | 176.8 | 1.54 | `16.30 ± 0.90` | `2.91` (**`5.60×`**, `+14.9σ`) | `5.62×` | `3.14×` | `2.80×` |
| Main (gas peak) | 176.8 | 2.07 | `10.80 ± 0.60` | `3.56` (**`3.04×`**, `+12.1σ`) | `3.05×` | `3.04×` | `1.52×` |
| Sub (BCG) | 80.0 | 0.22 | `4.30 ± 0.20` | `0.47` (**`9.16×`**, `+19.2σ`) | `9.19×` | `4.43×` | `4.58×` |
| Sub (gas peak) | 80.0 | 0.43 | `2.10 ± 0.20` | `0.73` (**`2.86×`**, `+6.8σ`) | `2.87×` | `2.86×` | `1.43×` |
| ACS field (`1300×830`) | 586.1 | 14.30 | `91.00 ± 10.00` | `28.63` (**`3.18×`**, `+6.2σ`) | `3.19×` | `3.18×` | `1.59×` |

Clowe et al. (2006) Table 2 sharpens the spatial contrast even further (`100 kpc` circular apertures):

| Peak | `M_X` (`10¹² M_☉`) | `M_*` (`10¹² M_☉`) | Lensing `κ̄` |
|---|---:|---:|---:|
| Main cluster BCG | `5.5 ± 0.6` | `0.54 ± 0.08` | **`0.36 ± 0.06`** |
| Main cluster plasma | `6.6 ± 0.7` | `0.23 ± 0.02` | `0.05 ± 0.06` |
| Subcluster BCG | `2.7 ± 0.3` | `0.58 ± 0.09` | **`0.20 ± 0.05`** |
| Subcluster plasma | `5.8 ± 0.6` | `0.12 ± 0.01` | `0.02 ± 0.06` |

---

## 3. Two Framework Extensions — Both Fail

1. **Pre-merger lag memory** (1 structural choice: the substrate keeps tracking the pre-shock gas mass attached to the collisionless BCGs). This fixes the peak *locations*, because the extra mass stays on the galaxies instead of the shocked gas. It does **not** fix the amplitude: the Main S cD is still short by **`3.14×`** and the Sub BCG by **`4.43×`**.
2. **Line-of-sight sheet projection** (1 free parameter, tested at `f_proj = 2.0`). This halves the shortfall everywhere, bringing the gas peaks to `1.43×–1.52×` and the ACS field to `1.59×`, but leaving the BCGs short by **`2.80×–4.58×`**. Closing the Sub BCG gap purely by line-of-sight geometry would require an implausible **`~9×`** projection aligned directly along our sightline — and Clowe et al. (2006) show why two such coincidental alignments on both BCGs simultaneously have probability `≪ 10⁻⁸`.

---

## 4. What Earlier Simulations Did Wrong — and What It Would Actually Take

Earlier toy simulations in `rust/dark-substrate` (`bullet_cluster.rs`) and `rust/dm-landscape` (`bullet_architectures.rs`, `shell_lensing_2d.rs`) got a passing spatial offset only by injecting **collisionless dark pockets (`Regime A`)** with a Planck-ratio dark mass fraction (`5.39:1`) put in by hand. The pure baryon-sourced version (`Regime B`) always failed the offset (`0.0 kpc`).

For this framework to genuinely solve the Bullet Cluster **without** putting dark matter back in by hand, it would need all three of the following derived from first principles:

1. **Why the missing mass decouples from shocked X-ray plasma** (stays anchored on the collisionless galaxies after ram-pressure stripping).
2. **Why cluster cores need `3×–9×` more gravitating mass than `M_b · D(g_bar / a_H(z))` supplies** (either a scale-dependent jump in effective acceleration above galaxy scales, or a genuinely separate collisionless component such as misaligned bulk/high-D matter or sterile/neutrino-scale dark mass whose `Ω_DM / Ω_b ≈ 5.4` is derived, not fitted).
3. **Why the extra mass passes through itself cleanly** (cross-section `σ/m ≲ 1 cm²/g`) and matches the **Clowe et al. (2006)** plasma residual `κ̄ ≈ 0.02–0.05` while reproducing `κ̄ ≈ 0.20–0.36` at the BCGs.

Until those exist, the Bullet Cluster remains an **open failure** of the pure baryon-sourced 2D-pinned law.
