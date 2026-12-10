# Formal proofs for the least optical roughness of a pure state

The input is an entire Bargmann wave function on a finite-dimensional complex mode space, normalized in Gaussian square norm. The quantity being minimized is the integral of the squared Weyl characteristic multiplied by the squared diffusion loss. No photon cutoff or mean-energy bound is assumed.

| Result in the paper | Lean declaration |
| --- | --- |
| Theorem 1.1, minimum and all equality cases | [physical_roughness_minimum](OpticalPhysicalMinimum.lean) |
| Theorem 4.1, largest positive coefficient over all normalized pure inputs | [physical_optimal_remainder](OpticalPhysicalSharp.lean) |
| Even-photon expansion of the physical diffusion integral | [physical_photon_spectrum](OpticalPhysicalSpectrum.lean) |
| Zeroth photon weight equals the squared norm of the relative-vacuum projection | [zero_sector_is_vacuum](OpticalZeroSector.lean) |
| One-mode optical estimate with coefficient 37/54 | [physical_one_mode_stability](OpticalPhysicalMinimum.lean) |
| Exact relative weights for two identical number states | [physical_number_prob](OpticalNumberWeights.lean) |
| Strictness for nonvacuum relative spectra at unit diffusion scale | [unit_scale_strict](OpticalStability.lean) |
| Heterodyne formula, optical-scale constants and the unsquared one-mode bound | [OpticalReadouts](OpticalReadouts.lean) |

The formalization starts with the Bargmann representation of a pure state. The paper supplies the phase-space conventions, the identification with the Wigner–Husimi definition and the mixed thermal example in Section 5.

## Reproduction

The Lean toolchain is 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The last command rebuilds every local module in a fresh object directory, treats warnings as errors and records the source hashes and the axioms printed for each audited theorem. Its default is two compiler processes. The [verification record](verification.txt) belongs to this revision. The only reported foundations are propositional extensionality, classical choice and quotient soundness.
