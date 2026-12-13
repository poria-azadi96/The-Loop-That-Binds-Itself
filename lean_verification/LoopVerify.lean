module

public import LoopVerify.Section2_Defs
public import LoopVerify.Section2_Prop25
public import LoopVerify.Section3_4_MicroMacro
public import LoopVerify.Section5_UltrastableRescue
public import LoopVerify.Section6_Auxotrophy

@[expose] public section

/-!
# Root Verification Module for "The Loop That Binds Itself: Where Automation Ends and Autonomy Begins"

Imports all formalized sections (aligned with the final *Journal of Theoretical Biology* manuscript):
* `LoopVerify.Section2_Defs`: Chemotaxis integral feedback (Section 2.2), slow-fast closure
  definitions and endogenous viability kernel `K_v = (X × Θ) \ B_extinct` (Section 2.3,
  Eqs. 2–6), Nagumo tangential condition via `tangentConeAt`, boundary absorption under
  Assumption 2.1, and automated device persistence/collapse (Section 2.4, Case 1).
* `LoopVerify.Section2_Prop25`: Protocell slow-fast model (Section 2.4, Case 2), normal
  hyperbolicity, strict unimodality, Proposition 2.5 (subcritical full 2D extinction,
  supercritical ordering & stability, Jacobian/eigenvalues/separatrix Eqs. 7–17),
  Remark 2.6 (divergent boundary-rupture extension Eq. 18), and Corollary 2.7
  (thermodynamic power balance, Lyapunov potential `V_bio` Eqs. 19–20, and Appendix A.1 Eqs. 38–40).
* `LoopVerify.Section3_4_MicroMacro`: Section 3.2 Proposition 3.1 (finite-horizon decidability &
  Halting-problem undecidability reduction), Section 3.3 causal-state equivalence, statistical
  complexity nonnegativity, exact FTC identity for `V_endo` (Eqs. 22–24), and Section 4.1
  Rosen's `(M,R)` closure + unrestricted-space injectivity obstruction (Eq. 25).
* `LoopVerify.Section5_UltrastableRescue`: Section 4.2 & Proposition 4.1 (Eqs. 27–31;
  note `α` in Lean corresponds to curvature `κ` in the manuscript): viable configuration window,
  slow-manifold capture and locking, deterministic grace time, uniform diffusivity margin, and
  Markov asymptotic rescue.
* `LoopVerify.Section6_Auxotrophy`: Section 5.1 free-energy-weighted autonomy index `χ_auto`,
  two-constraint auxotrophy steady-state formulas Eqs. (32)–(37), vitamin auxotrophy bound,
  holobiont restoration, and cryptobiosis collapse-time stretching.
-/
