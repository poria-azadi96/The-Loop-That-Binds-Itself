# The Loop That Binds Itself: Where Automation Ends and Autonomy Begins

Companion code, figure-generation scripts, compiled manuscript, and machine-checked **Lean 4** formal proofs for:

> **Azadi, P. (2026).** *The Loop That Binds Itself: Where Automation Ends and Autonomy Begins.* Manuscript submitted to *Journal of Theoretical Biology*.

---

## Overview

This repository accompanies the manuscript establishing a formal demarcation between heteronomous automation and biological autonomy within a coupled slow–fast dynamical framework over fast metabolic/sensorimotor states $x(t)$ and slow structural/catalytic constraints $\Theta(t)$:

1. **Constitutive Slow–Fast Core & Viability Kernels (Section 2):** Grounds autonomy in an endogenous viability kernel $\mathcal{K}_v(\mathcal{E}) = (\mathcal{X} \times \Theta) \setminus \mathcal{B}_{\text{extinct}}(\mathcal{E})$ sustained above a critical saddle-node bifurcation threshold $\mu_v(s) = s/s_{\text{crit}} = 1$, deriving physical kinetic setpoints $r_{\text{der}}(\Theta)$, the Fenichel separatrix boundary, the divergent boundary-rupture extension, and a non-convex double-well effective viability potential $V_{\text{bio}}(\theta; s)$.
2. **Micro-Timescale Regulation & Semiotic Closure (Section 3):** Connects finite-horizon decidability vs. idealized infinite-horizon Halting-Problem undecidability, $\epsilon$-machine statistical complexity $C_\mu$, and thermodynamic endogenous semiotic valuation $\mathcal{V}_{\text{endo}}(\sigma_i)$.
3. **Macro-Timescale Closure Synthesis, Ultrastable Rescue & OEE (Section 4):** Unifies five major closure traditions (`(M,R)` systems, autopoiesis, work–constraint cycles, closure of constraints, and semantic closure), proves analytically and verifies numerically that stress-gated ultrastable exploration rescues viability as $\sigma_{\text{explore}}^2 / \varepsilon \to \infty$, and resolves language-relative non-prestatability ($\mathcal{L}_0 \to \mathcal{L}_1$).
4. **Graded Autonomy Index & Borderline Regimes (Section 5):** Introduces the dimensionless free-energy-weighted autonomy index $\chi_{\text{auto}} \in [0, 1]$ and applies $(\mu_v, \chi_{\text{auto}})$ to vitamin auxotrophy, obligate endosymbionts and holobionts, cryptobiosis, Xenobots, viruses, and *in-silico* AI/active inference.

---

## Repository Structure

```text
.
├── the_loop_that_binds_itself_JTB_revised.tex   # Manuscript LaTeX source
├── the_loop_that_binds_itself_JTB_revised.pdf   # Compiled manuscript PDF (30 pages)
├── lean_verification/                           # Lean 4 (v4.37.0-rc1) + Mathlib formal proofs
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   ├── LoopVerify.lean
│   └── LoopVerify/
│       ├── Section2_Defs.lean
│       ├── Section2_Prop25.lean
│       ├── Section3_4_MicroMacro.lean
│       ├── Section5_UltrastableRescue.lean
│       └── Section6_Auxotrophy.lean
├── scripts/                                     # Reproducible numerical verification & figures
│   ├── plot_style.py
│   ├── fig2_phase_bifurcation_landscape.py
│   ├── fig3_ultrastable_rescue.py
│   ├── fig4_autonomy_index_borderline.py
│   └── run_all.py
├── figures/                                     # Publication-grade 300 DPI PNG & vector PDF figures
├── requirements.txt
└── LICENSE
```

---

## Reproducing the Machine-Checked Lean 4 Proofs

Requires [Elan / Lean 4](https://github.com/leanprover/elan) matching `lean_verification/lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`).

```bash
cd lean_verification
lake exe cache get
lake build LoopVerify
```

- **Status:** All **100 public theorems and lemmas** across the 5 `LoopVerify` modules compile cleanly with **zero `sorry` placeholders** and depend exclusively on the standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Note that in `LoopVerify/Section5_UltrastableRescue.lean`, the configuration stress-sensitivity curvature $\kappa$ is denoted $\alpha$.

---

## Reproducing Numerical Checks & Figures

```bash
pip install -r requirements.txt
python3 scripts/run_all.py
```

This command:
1. Cross-checks the closed-form logarithmic viability potential $V_{\text{bio}}(\theta; s)$ (Appendix A.1) against adaptive Gaussian quadrature (`scipy.integrate.quad`, maximum error $< 10^{-14}$).
2. Reproduces the $N = 300$ Euler–Maruyama Monte Carlo verification in **Table 2** (including one-sided 95% Wilson score lower bounds) and generates `figures/fig2_*.png/.pdf`, `figures/fig3_*.png/.pdf`, and `figures/fig4_*.png/.pdf`.

---

## Traceability Map

| Manuscript Section | Analytical / Numerical Result | Lean 4 Module | Script / Figure |
| :--- | :--- | :--- | :--- |
| **Sec. 2.2–2.4 (Case 1)** | Chemotaxis setpoint, Eq. (3) absorption, Eqs. (4)–(6), Case 1 collapse | `Section2_Defs.lean` | `figures/fig1.jpg` (Fig. 1) |
| **Sec. 2.4 (Case 2)** | Eqs. (7)–(20), Prop. 2.5, Rem. 2.6, 2D collapse, Cor. 2.7, App. A.1 | `Section2_Prop25.lean` | `scripts/fig2_phase_bifurcation_landscape.py` |
| **Secs. 3 & 4.1** | Prop. 3.1, Eqs. (22)–(24), Eq. (25) $(M,R)$ closure | `Section3_4_MicroMacro.lean` | Table 1 conceptual synthesis |
| **Sec. 4.2** | Prop. 4.1, Eqs. (27)–(31), Table 2 Monte Carlo verification | `Section5_UltrastableRescue.lean` | `scripts/fig3_ultrastable_rescue.py` |
| **Sec. 5.1** | Eqs. (32)–(37), auxotrophy, holobiont & cryptobiosis regimes | `Section6_Auxotrophy.lean` | `scripts/fig4_autonomy_index_borderline.py` |

---

## Citation

```bibtex
@article{azadi2026loop,
  author  = {Azadi, Poria},
  title   = {The Loop That Binds Itself: Where Automation Ends and Autonomy Begins},
  year    = {2026},
  note    = {Submitted to Journal of Theoretical Biology; companion Lean 4 and numerical repository}
}
```

## License

Released under the [MIT License](LICENSE).
