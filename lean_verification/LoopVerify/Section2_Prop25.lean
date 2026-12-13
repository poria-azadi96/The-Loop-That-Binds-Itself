module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Section 2.4 (Case 2) & Proposition 2.5: Analytical Slow-Fast Protocell Model

Formalizes Section 2.4 (Case 2), Proposition 2.5, Remark 2.6, and Corollary 2.7
(Eqs. 7–20 and Appendix A.1 Eqs. 38–40):
* Slow manifold `x*(θ)`, normal hyperbolicity (`∂f/∂x ≤ -d_x < 0` on `ℝ≥0^2`, strict on `θ > 0`),
  strict unimodality, peak location `θ_max`, and peak value `x*_max` (Eqs. 9–10).
* Derived metabolic setpoint `x_req` (Eq. 12), quadratic equilibrium equation (Eq. 13),
  critical threshold `s_crit` and viability margin `μ_v` (Eq. 14).
* Subcritical regime (`μ_v < 1`): absence of nonnegative real roots (while negative roots can
  still occur in `ℝ`) and global 2D exponential collapse `θ(t) → 0` for every `ε > 0`.
* Supercritical regime (`μ_v > 1`): exact positive roots `0 < θ_crit < θ_max < θ_DKS` (Eq. 15),
  reduced-flow stability (`g'(θ_crit) > 0`, `g'(θ_DKS) < 0`).
* Full 2D Jacobian at `P_saddle` via `HasFDerivAt` (Eq. 17), negative determinant, exact
  eigenvalues and `O(ε)` / `O(ε^2)` expansions, eigenvector, and first-order Fenichel
  separatrix expansion (Eq. 16).
* Remark 2.6 (divergent boundary-rupture extension Eq. 18) and Corollary 2.7 (power balance,
  non-convex double-well potential `V_bio` Eqs. 19–20, and closed form Eqs. 38–40).
-/

noncomputable section

open Filter Set Real Matrix
open scoped Topology Matrix

namespace LoopVerify

/-- Parameters of the slow-fast basic autonomous protocell model (Eqs. 7–8). -/
structure ProtocellParams where
  K_M : ℝ
  d_x : ℝ
  k_w : ℝ
  η : ℝ
  γ : ℝ
  s : ℝ
  ε : ℝ
  hKM : 0 < K_M
  hdx : 0 < d_x
  hkw : 0 < k_w
  hη : 0 < η
  hγ : 0 < γ
  hs : 0 < s
  hε : 0 < ε

namespace ProtocellParams

/-- Fast dynamics vector field `ẋ = f(x, θ)` from Eq. (7). -/
def fastField (p : ProtocellParams) (x θ : ℝ) : ℝ :=
  p.s * θ / (p.K_M + θ) - p.d_x * x - p.k_w * θ * x

/-- Slow dynamics vector field `θ̇ = ε(η k_w θ x - γ θ + R_ext)` from Eq. (8). -/
def slowField (p : ProtocellParams) (Rext x θ : ℝ) : ℝ :=
  p.ε * (p.η * p.k_w * θ * x - p.γ * θ + Rext)

/-- Critical slow manifold `x*(θ) = s θ / ((K_M + θ)(d_x + k_w θ))` from Eq. (9). -/
def xStar (p : ProtocellParams) (θ : ℝ) : ℝ :=
  p.s * θ / ((p.K_M + θ) * (p.d_x + p.k_w * θ))

/-- Peak catalytic constraint `θ_max = √(d_x K_M / k_w)`. -/
def θ_max (p : ProtocellParams) : ℝ :=
  √(p.d_x * p.K_M / p.k_w)

/-- Peak metabolic precursor concentration `x*_max(s) = s / (√d_x + √(k_w K_M))^2` from Eq. (10). -/
def xStar_max (p : ProtocellParams) : ℝ :=
  p.s / (√p.d_x + √(p.k_w * p.K_M)) ^ 2

/-- Derived metabolic setpoint `x_req = γ / (η k_w)` from Eq. (12). -/
def x_req (p : ProtocellParams) : ℝ :=
  p.γ / (p.η * p.k_w)

/-- Critical saddle-node bifurcation threshold `s_crit` from Eq. (14). -/
def s_crit (p : ProtocellParams) : ℝ :=
  p.x_req * (√p.d_x + √(p.k_w * p.K_M)) ^ 2

/-- Dimensionless viability margin `μ_v(s) = s / s_crit` from Eq. (14). -/
def μ_v (p : ProtocellParams) : ℝ :=
  p.s / p.s_crit

/-- Quadratic equilibrium polynomial from Eq. (13). -/
def quadPoly (p : ProtocellParams) (θ : ℝ) : ℝ :=
  p.γ * p.k_w * θ ^ 2 + (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) * θ +
    p.γ * p.d_x * p.K_M

/-- Discriminant `Δ(s)` of Eq. (13). -/
def disc (p : ProtocellParams) : ℝ :=
  (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) ^ 2 -
    4 * p.γ ^ 2 * p.d_x * p.k_w * p.K_M

/-- Smaller positive root `θ_crit(s)` from Eq. (15). -/
def θ_crit (p : ProtocellParams) : ℝ :=
  (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) - √(p.disc)) / (2 * p.γ * p.k_w)

/-- Larger positive root `θ_DKS(s)` from Eq. (15). -/
def θ_DKS (p : ProtocellParams) : ℝ :=
  (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) + √(p.disc)) / (2 * p.γ * p.k_w)

/-- Exact derivative of `x*(θ)`: `s (d_x K_M - k_w θ^2) / ((K_M + θ)(d_x + k_w θ))^2`. -/
def dxStar (p : ProtocellParams) (θ : ℝ) : ℝ :=
  p.s * (p.d_x * p.K_M - p.k_w * θ ^ 2) / ((p.K_M + θ) * (p.d_x + p.k_w * θ)) ^ 2

/-! ### Basic Positivity and Normal Hyperbolicity -/

lemma denom1_pos (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) : 0 < p.K_M + θ := by
  linarith [p.hKM]

lemma denom2_pos (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) : 0 < p.d_x + p.k_w * θ := by
  have : 0 ≤ p.k_w * θ := mul_nonneg p.hkw.le hθ
  linarith [p.hdx]

lemma denom_pos (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < (p.K_M + θ) * (p.d_x + p.k_w * θ) :=
  mul_pos (p.denom1_pos hθ) (p.denom2_pos hθ)

theorem xStar_nonneg (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ p.xStar θ := by
  unfold xStar
  exact div_nonneg (mul_nonneg p.hs.le hθ) (p.denom_pos hθ).le

theorem xStar_pos (p : ProtocellParams) {θ : ℝ} (hθ : 0 < θ) : 0 < p.xStar θ := by
  unfold xStar
  exact div_pos (mul_pos p.hs hθ) (p.denom_pos hθ.le)

theorem x_req_pos (p : ProtocellParams) : 0 < p.x_req := by
  unfold x_req
  exact div_pos p.hγ (mul_pos p.hη p.hkw)

theorem θ_max_pos (p : ProtocellParams) : 0 < p.θ_max := by
  unfold θ_max
  exact Real.sqrt_pos.mpr (div_pos (mul_pos p.hdx p.hKM) p.hkw)

theorem k_w_mul_θ_max_sq (p : ProtocellParams) : p.k_w * p.θ_max ^ 2 = p.d_x * p.K_M := by
  unfold θ_max
  have hnonneg : 0 ≤ p.d_x * p.K_M / p.k_w := div_nonneg (mul_nonneg p.hdx.le p.hKM.le) p.hkw.le
  rw [Real.sq_sqrt hnonneg]
  field_simp [p.hkw.ne']

theorem fastField_eq_factor (p : ProtocellParams) {x θ : ℝ} (hθ : 0 ≤ θ) :
    p.fastField x θ = (p.d_x + p.k_w * θ) * (p.xStar θ - x) := by
  have h2 : p.d_x + p.k_w * θ ≠ 0 := (p.denom2_pos hθ).ne'
  unfold fastField xStar
  have hterm : (p.d_x + p.k_w * θ) * (p.s * θ / ((p.K_M + θ) * (p.d_x + p.k_w * θ))) =
      p.s * θ / (p.K_M + θ) := by
    calc
      (p.d_x + p.k_w * θ) * (p.s * θ / ((p.K_M + θ) * (p.d_x + p.k_w * θ)))
          = (p.s * θ * (p.d_x + p.k_w * θ)) / ((p.K_M + θ) * (p.d_x + p.k_w * θ)) := by ring
      _ = p.s * θ / (p.K_M + θ) := mul_div_mul_right (p.s * θ) (p.K_M + θ) h2
  rw [mul_sub, hterm]
  ring

/-- Normal hyperbolicity of `M_0`: `∂f/∂x = -(d_x + k_w θ)`.
On `ℝ_{≥0}^2` this is `≤ -d_x < 0` (equality holds at `θ = 0`, and strict `< -d_x` holds
whenever `θ > 0`). -/
theorem fastField_hasDerivAt_x (p : ProtocellParams) (x θ : ℝ) :
    HasDerivAt (fun x' => p.fastField x' θ) (-(p.d_x + p.k_w * θ)) x := by
  unfold fastField
  have hc : HasDerivAt (fun _ : ℝ => p.s * θ / (p.K_M + θ)) 0 x := hasDerivAt_const x _
  have h1 : HasDerivAt (fun x' => p.d_x * x') p.d_x x := by
    simpa using (hasDerivAt_id x).const_mul p.d_x
  have h2 : HasDerivAt (fun x' => p.k_w * θ * x') (p.k_w * θ) x := by
    simpa using (hasDerivAt_id x).const_mul (p.k_w * θ)
  convert (hc.sub h1).sub h2 using 1
  ring

theorem normal_hyperbolicity_nonneg (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) :
    -(p.d_x + p.k_w * θ) ≤ -p.d_x ∧ -p.d_x < 0 := by
  have hkwθ : 0 ≤ p.k_w * θ := mul_nonneg p.hkw.le hθ
  exact ⟨by linarith, neg_lt_zero.mpr p.hdx⟩

theorem normal_hyperbolicity_pos (p : ProtocellParams) {θ : ℝ} (hθ : 0 < θ) :
    -(p.d_x + p.k_w * θ) < -p.d_x := by
  have hkwθ : 0 < p.k_w * θ := mul_pos p.hkw hθ
  linarith

/-! ### Derivative, Strict Unimodality, and Eq. (10) -/

theorem xStar_hasDerivAt (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) :
    HasDerivAt p.xStar (p.dxStar θ) θ := by
  have hden : (p.K_M + θ) * (p.d_x + p.k_w * θ) ≠ 0 := (p.denom_pos hθ).ne'
  have hnum : HasDerivAt (fun t => p.s * t) p.s θ := by
    simpa using (hasDerivAt_id θ).const_mul p.s
  have hf1 : HasDerivAt (fun t => p.K_M + t) 1 θ := by
    simpa using (hasDerivAt_const θ p.K_M).fun_add (hasDerivAt_id θ)
  have hf2 : HasDerivAt (fun t => p.d_x + p.k_w * t) p.k_w θ := by
    simpa using (hasDerivAt_const θ p.d_x).fun_add ((hasDerivAt_id θ).const_mul p.k_w)
  have hden_deriv : HasDerivAt (fun t => (p.K_M + t) * (p.d_x + p.k_w * t))
      (1 * (p.d_x + p.k_w * θ) + (p.K_M + θ) * p.k_w) θ :=
    hf1.fun_mul hf2
  unfold xStar dxStar
  convert hnum.fun_div hden_deriv hden using 1
  field_simp [hden]
  ring

theorem dxStar_pos_of_lt (p : ProtocellParams) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < p.θ_max) :
    0 < p.dxStar θ := by
  unfold dxStar
  have hden2 : 0 < ((p.K_M + θ) * (p.d_x + p.k_w * θ)) ^ 2 := sq_pos_of_pos (p.denom_pos hθ0)
  have hsq : θ ^ 2 < p.θ_max ^ 2 := sq_lt_sq' (by linarith [p.θ_max_pos]) hθ
  have hnum : 0 < p.s * (p.d_x * p.K_M - p.k_w * θ ^ 2) := by
    have hkw_lt : p.k_w * θ ^ 2 < p.k_w * p.θ_max ^ 2 := mul_lt_mul_of_pos_left hsq p.hkw
    rw [p.k_w_mul_θ_max_sq] at hkw_lt
    exact mul_pos p.hs (sub_pos.mpr hkw_lt)
  exact div_pos hnum hden2

theorem dxStar_neg_of_gt (p : ProtocellParams) {θ : ℝ} (hθ : p.θ_max < θ) :
    p.dxStar θ < 0 := by
  have hθ0 : 0 ≤ θ := le_trans p.θ_max_pos.le hθ.le
  unfold dxStar
  have hden2 : 0 < ((p.K_M + θ) * (p.d_x + p.k_w * θ)) ^ 2 := sq_pos_of_pos (p.denom_pos hθ0)
  have hsq : p.θ_max ^ 2 < θ ^ 2 := sq_lt_sq' (by linarith [p.θ_max_pos]) hθ
  have hnum : p.s * (p.d_x * p.K_M - p.k_w * θ ^ 2) < 0 := by
    have hkw_lt : p.k_w * p.θ_max ^ 2 < p.k_w * θ ^ 2 := mul_lt_mul_of_pos_left hsq p.hkw
    rw [p.k_w_mul_θ_max_sq] at hkw_lt
    exact mul_neg_of_pos_of_neg p.hs (sub_neg.mpr hkw_lt)
  exact div_neg_of_neg_of_pos hnum hden2

theorem dxStar_at_θ_max (p : ProtocellParams) : p.dxStar p.θ_max = 0 := by
  unfold dxStar
  rw [p.k_w_mul_θ_max_sq, sub_self, mul_zero, zero_div]

theorem xStar_continuousOn (p : ProtocellParams) : ContinuousOn p.xStar (Set.Ici 0) := by
  intro θ hθ
  exact (p.xStar_hasDerivAt hθ).continuousAt.continuousWithinAt

theorem xStar_strictMonoOn (p : ProtocellParams) :
    StrictMonoOn p.xStar (Set.Icc 0 p.θ_max) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 p.θ_max)
  · exact p.xStar_continuousOn.mono Set.Icc_subset_Ici_self
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [(p.xStar_hasDerivAt hθ.1.le).deriv]
    exact p.dxStar_pos_of_lt hθ.1.le hθ.2

theorem xStar_strictAntiOn (p : ProtocellParams) :
    StrictAntiOn p.xStar (Set.Ici p.θ_max) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici p.θ_max)
  · exact p.xStar_continuousOn.mono (Set.Ici_subset_Ici.mpr p.θ_max_pos.le)
  · intro θ hθ
    rw [interior_Ici] at hθ
    have hθ0 : 0 ≤ θ := le_trans p.θ_max_pos.le hθ.le
    rw [(p.xStar_hasDerivAt hθ0).deriv]
    exact p.dxStar_neg_of_gt hθ

/-- Eq. (10): `x*(θ_max) = s / (√d_x + √(k_w K_M))^2`. -/
theorem xStar_at_θ_max_eq (p : ProtocellParams) : p.xStar p.θ_max = p.xStar_max := by
  unfold xStar xStar_max
  have hθm : 0 < p.θ_max := p.θ_max_pos
  have hsum_pos : 0 < √p.d_x + √(p.k_w * p.K_M) := by
    positivity [Real.sqrt_pos.mpr p.hdx, Real.sqrt_pos.mpr (mul_pos p.hkw p.hKM)]
  have hkey : (p.K_M + p.θ_max) * (p.d_x + p.k_w * p.θ_max) =
      p.θ_max * (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
    have hsq_dx : (√p.d_x) ^ 2 = p.d_x := Real.sq_sqrt p.hdx.le
    have hsq_kwKM : (√(p.k_w * p.K_M)) ^ 2 = p.k_w * p.K_M :=
      Real.sq_sqrt (mul_nonneg p.hkw.le p.hKM.le)
    have hsqrt_prod : p.θ_max * (√p.d_x * √(p.k_w * p.K_M)) = p.d_x * p.K_M := by
      have h1 : √p.d_x * √(p.k_w * p.K_M) = √(p.d_x * (p.k_w * p.K_M)) :=
        (Real.sqrt_mul p.hdx.le _).symm
      rw [h1]
      unfold θ_max
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg p.hdx.le p.hKM.le) p.hkw.le)]
      have heq : p.d_x * p.K_M / p.k_w * (p.d_x * (p.k_w * p.K_M)) = (p.d_x * p.K_M) ^ 2 := by
        field_simp [p.hkw.ne']
      rw [heq, Real.sqrt_sq (mul_nonneg p.hdx.le p.hKM.le)]
    calc
      (p.K_M + p.θ_max) * (p.d_x + p.k_w * p.θ_max)
          = p.d_x * p.K_M + p.k_w * p.θ_max ^ 2 + (p.d_x + p.k_w * p.K_M) * p.θ_max := by ring
      _ = p.d_x * p.K_M + p.d_x * p.K_M + ((√p.d_x) ^ 2 + (√(p.k_w * p.K_M)) ^ 2) * p.θ_max := by
            rw [p.k_w_mul_θ_max_sq, hsq_dx, hsq_kwKM]
      _ = 2 * (p.θ_max * (√p.d_x * √(p.k_w * p.K_M))) +
            ((√p.d_x) ^ 2 + (√(p.k_w * p.K_M)) ^ 2) * p.θ_max := by
            rw [hsqrt_prod]; ring
      _ = p.θ_max * (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by ring
  rw [hkey]
  field_simp [hθm.ne', hsum_pos.ne']

theorem xStar_le_max (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) :
    p.xStar θ ≤ p.xStar_max := by
  rw [← p.xStar_at_θ_max_eq]
  rcases le_or_gt θ p.θ_max with h | h
  · exact p.xStar_strictMonoOn.monotoneOn ⟨hθ, h⟩ ⟨p.θ_max_pos.le, le_rfl⟩ h
  · exact p.xStar_strictAntiOn.antitoneOn le_rfl h.le h.le

theorem xStar_lt_max_of_ne (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) (hne : θ ≠ p.θ_max) :
    p.xStar θ < p.xStar_max := by
  rw [← p.xStar_at_θ_max_eq]
  rcases lt_or_gt_of_ne hne with h | h
  · exact p.xStar_strictMonoOn ⟨hθ, h.le⟩ ⟨p.θ_max_pos.le, le_rfl⟩ h
  · exact p.xStar_strictAntiOn le_rfl h.le h

/-! ### Proposition 2.5(1)–(2): Derived Setpoint, Quadratic Equation, Critical Threshold -/

/-- Eq. (11): Reduced dynamics on `M_0` factors via `x*(θ) - x_req`. -/
theorem slowField_on_M0 (p : ProtocellParams) (θ : ℝ) :
    p.slowField 0 (p.xStar θ) θ = p.ε * p.η * p.k_w * θ * (p.xStar θ - p.x_req) := by
  unfold slowField x_req
  field_simp [p.hη.ne', p.hkw.ne']
  ring

/-- Eq. (13): `x*(θ) - x_req` has the opposite sign of `quadPoly p θ`. -/
theorem xStar_sub_xReq_eq (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) :
    p.xStar θ - p.x_req =
      -(p.quadPoly θ) / (p.η * p.k_w * (p.K_M + θ) * (p.d_x + p.k_w * θ)) := by
  have hden1 : p.K_M + θ ≠ 0 := (p.denom1_pos hθ).ne'
  have hden2 : p.d_x + p.k_w * θ ≠ 0 := (p.denom2_pos hθ).ne'
  have hden : p.η * p.k_w * (p.K_M + θ) * (p.d_x + p.k_w * θ) ≠ 0 := by
    positivity [p.hη, p.hkw, p.denom1_pos hθ, p.denom2_pos hθ]
  rw [eq_div_iff hden]
  unfold xStar x_req quadPoly
  have hA : (p.s * θ / ((p.K_M + θ) * (p.d_x + p.k_w * θ))) *
      (p.η * p.k_w * (p.K_M + θ) * (p.d_x + p.k_w * θ)) = p.s * θ * (p.η * p.k_w) := by
    calc
      (p.s * θ / ((p.K_M + θ) * (p.d_x + p.k_w * θ))) *
          (p.η * p.k_w * (p.K_M + θ) * (p.d_x + p.k_w * θ))
          = (p.s * θ * (p.η * p.k_w)) *
              (((p.K_M + θ) * (p.d_x + p.k_w * θ)) / ((p.K_M + θ) * (p.d_x + p.k_w * θ))) := by ring
      _ = p.s * θ * (p.η * p.k_w) := by rw [div_self (mul_ne_zero hden1 hden2), mul_one]
  have hB : (p.γ / (p.η * p.k_w)) *
      (p.η * p.k_w * (p.K_M + θ) * (p.d_x + p.k_w * θ)) =
      p.γ * (p.K_M + θ) * (p.d_x + p.k_w * θ) := by
    calc
      (p.γ / (p.η * p.k_w)) * (p.η * p.k_w * (p.K_M + θ) * (p.d_x + p.k_w * θ))
          = p.γ * (p.K_M + θ) * (p.d_x + p.k_w * θ) * ((p.η * p.k_w) / (p.η * p.k_w)) := by ring
      _ = p.γ * (p.K_M + θ) * (p.d_x + p.k_w * θ) := by
            rw [div_self (mul_ne_zero p.hη.ne' p.hkw.ne'), mul_one]
  rw [sub_mul, hA, hB]
  ring

theorem xStar_eq_xReq_iff (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) :
    p.xStar θ = p.x_req ↔ p.quadPoly θ = 0 := by
  have hden : 0 < p.η * p.k_w * (p.K_M + θ) * (p.d_x + p.k_w * θ) :=
    mul_pos (mul_pos (mul_pos p.hη p.hkw) (p.denom1_pos hθ)) (p.denom2_pos hθ)
  rw [← sub_eq_zero, p.xStar_sub_xReq_eq hθ, div_eq_zero_iff]
  simp [hden.ne']

theorem xStar_lt_xReq_iff (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) :
    p.xStar θ < p.x_req ↔ 0 < p.quadPoly θ := by
  have hden : 0 < p.η * p.k_w * (p.K_M + θ) * (p.d_x + p.k_w * θ) :=
    mul_pos (mul_pos (mul_pos p.hη p.hkw) (p.denom1_pos hθ)) (p.denom2_pos hθ)
  rw [← sub_neg, p.xStar_sub_xReq_eq hθ, div_neg_iff]
  constructor
  · rintro (⟨hneg, _⟩ | ⟨_, hpos⟩)
    · linarith
    · linarith
  · intro hq
    right
    exact ⟨by linarith, hden⟩

theorem xStar_gt_xReq_iff (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) :
    p.x_req < p.xStar θ ↔ p.quadPoly θ < 0 := by
  have hden : 0 < p.η * p.k_w * (p.K_M + θ) * (p.d_x + p.k_w * θ) :=
    mul_pos (mul_pos (mul_pos p.hη p.hkw) (p.denom1_pos hθ)) (p.denom2_pos hθ)
  rw [← sub_pos, p.xStar_sub_xReq_eq hθ, div_pos_iff]
  constructor
  · rintro (⟨hpos, _⟩ | ⟨_, hneg⟩)
    · linarith
    · linarith
  · intro hq
    left
    exact ⟨by linarith, hden⟩

theorem s_crit_pos (p : ProtocellParams) : 0 < p.s_crit := by
  unfold s_crit x_req
  have hsum : 0 < √p.d_x + √(p.k_w * p.K_M) := by
    positivity [Real.sqrt_pos.mpr p.hdx, Real.sqrt_pos.mpr (mul_pos p.hkw p.hKM)]
  positivity [p.hγ, p.hη, p.hkw, hsum]

theorem xStar_max_sub_xReq (p : ProtocellParams) :
    p.xStar_max - p.x_req = (p.s - p.s_crit) / (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
  have hsum : (√p.d_x + √(p.k_w * p.K_M)) ^ 2 ≠ 0 := by
    have hp : 0 < √p.d_x + √(p.k_w * p.K_M) := by
      positivity [Real.sqrt_pos.mpr p.hdx, Real.sqrt_pos.mpr (mul_pos p.hkw p.hKM)]
    exact pow_ne_zero 2 hp.ne'
  unfold xStar_max s_crit
  rw [eq_div_iff hsum, sub_mul, div_mul_cancel₀ _ hsum]

theorem μ_v_lt_one_iff (p : ProtocellParams) : p.μ_v < 1 ↔ p.s < p.s_crit := by
  unfold μ_v
  exact div_lt_one p.s_crit_pos

theorem μ_v_gt_one_iff (p : ProtocellParams) : 1 < p.μ_v ↔ p.s_crit < p.s := by
  unfold μ_v
  exact one_lt_div p.s_crit_pos

/-- Exact factorization of the quadratic discriminant `Δ(s)`. -/
theorem disc_eq_factor (p : ProtocellParams) :
    p.disc = (p.η * p.k_w * (p.s_crit - p.s)) *
      (p.γ * (√p.d_x - √(p.k_w * p.K_M)) ^ 2 - p.η * p.k_w * p.s) := by
  have hsq_dx : (√p.d_x) ^ 2 = p.d_x := Real.sq_sqrt p.hdx.le
  have hsq_kwKM : (√(p.k_w * p.K_M)) ^ 2 = p.k_w * p.K_M :=
    Real.sq_sqrt (mul_nonneg p.hkw.le p.hKM.le)
  have h1 : p.η * p.k_w * p.s_crit = p.γ * (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
    unfold s_crit x_req
    field_simp [p.hη.ne', p.hkw.ne']
  have h2 : (√p.d_x + √(p.k_w * p.K_M)) ^ 2 * (√p.d_x - √(p.k_w * p.K_M)) ^ 2 =
      (p.d_x - p.k_w * p.K_M) ^ 2 := by
    calc
      (√p.d_x + √(p.k_w * p.K_M)) ^ 2 * (√p.d_x - √(p.k_w * p.K_M)) ^ 2
          = ((√p.d_x) ^ 2 - (√(p.k_w * p.K_M)) ^ 2) ^ 2 := by ring
      _ = (p.d_x - p.k_w * p.K_M) ^ 2 := by rw [hsq_dx, hsq_kwKM]
  have h3 : (√p.d_x + √(p.k_w * p.K_M)) ^ 2 + (√p.d_x - √(p.k_w * p.K_M)) ^ 2 =
      2 * (p.d_x + p.k_w * p.K_M) := by
    calc
      (√p.d_x + √(p.k_w * p.K_M)) ^ 2 + (√p.d_x - √(p.k_w * p.K_M)) ^ 2
          = 2 * ((√p.d_x) ^ 2 + (√(p.k_w * p.K_M)) ^ 2) := by ring
      _ = 2 * (p.d_x + p.k_w * p.K_M) := by rw [hsq_dx, hsq_kwKM]
  unfold disc
  rw [show p.η * p.k_w * (p.s_crit - p.s) = p.η * p.k_w * p.s_crit - p.η * p.k_w * p.s by ring, h1]
  calc
    (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) ^ 2 -
        4 * p.γ ^ 2 * p.d_x * p.k_w * p.K_M
        = p.γ ^ 2 * (p.d_x - p.k_w * p.K_M) ^ 2 -
            2 * p.γ * (p.d_x + p.k_w * p.K_M) * (p.η * p.k_w * p.s) +
            (p.η * p.k_w * p.s) ^ 2 := by ring
    _ = p.γ ^ 2 * ((√p.d_x + √(p.k_w * p.K_M)) ^ 2 * (√p.d_x - √(p.k_w * p.K_M)) ^ 2) -
          p.γ * ((√p.d_x + √(p.k_w * p.K_M)) ^ 2 + (√p.d_x - √(p.k_w * p.K_M)) ^ 2) *
            (p.η * p.k_w * p.s) +
          (p.η * p.k_w * p.s) ^ 2 := by rw [h2, h3]; ring
    _ = (p.γ * (√p.d_x + √(p.k_w * p.K_M)) ^ 2 - p.η * p.k_w * p.s) *
          (p.γ * (√p.d_x - √(p.k_w * p.K_M)) ^ 2 - p.η * p.k_w * p.s) := by ring

/-! ### Proposition 2.5(3), Subcritical (`μ_v < 1`): Collapse and Counterexample -/

theorem subcritical_no_nonneg_roots (p : ProtocellParams) (hsub : p.μ_v < 1) :
    ∀ θ ≥ 0, p.xStar θ < p.x_req ∧ 0 < p.quadPoly θ := by
  have hs : p.s < p.s_crit := p.μ_v_lt_one_iff.mp hsub
  have hsum_pos : 0 < (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
    have hp : 0 < √p.d_x + √(p.k_w * p.K_M) := by
      positivity [Real.sqrt_pos.mpr p.hdx, Real.sqrt_pos.mpr (mul_pos p.hkw p.hKM)]
    exact pow_pos hp 2
  have hmax_lt : p.xStar_max < p.x_req := by
    rw [← sub_neg, p.xStar_max_sub_xReq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hs) hsum_pos
  intro θ hθ
  have hlt : p.xStar θ < p.x_req := lt_of_le_of_lt (p.xStar_le_max hθ) hmax_lt
  exact ⟨hlt, (p.xStar_lt_xReq_iff hθ).mp hlt⟩

/-- Subcritical reduced dynamics on `M_0`: `θ̇ < 0` for all `θ > 0` and exponential decay `θ(t) → 0`. -/
theorem subcritical_reduced_collapse (p : ProtocellParams) (hsub : p.μ_v < 1)
    {θ : ℝ → ℝ} (hθ_nonneg : ∀ t ≥ 0, 0 ≤ θ t)
    (hODE : ∀ t ≥ 0, HasDerivAt θ (p.slowField 0 (p.xStar (θ t)) (θ t)) t) :
    (∀ t ≥ 0, 0 < θ t → p.slowField 0 (p.xStar (θ t)) (θ t) < 0) ∧
      Tendsto θ atTop (𝓝 0) := by
  have hs : p.s < p.s_crit := p.μ_v_lt_one_iff.mp hsub
  have hsum_pos : 0 < (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
    have hp : 0 < √p.d_x + √(p.k_w * p.K_M) := by
      positivity [Real.sqrt_pos.mpr p.hdx, Real.sqrt_pos.mpr (mul_pos p.hkw p.hKM)]
    exact pow_pos hp 2
  have hgap : 0 < p.x_req - p.xStar_max := by
    rw [← neg_sub, neg_pos, p.xStar_max_sub_xReq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hs) hsum_pos
  have hneg_flow : ∀ t ≥ 0, 0 < θ t → p.slowField 0 (p.xStar (θ t)) (θ t) < 0 := by
    intro t ht hθpos
    rw [p.slowField_on_M0]
    have hlt := (p.subcritical_no_nonneg_roots hsub (θ t) (hθ_nonneg t ht)).1
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (mul_pos p.hε p.hη) p.hkw) hθpos) (sub_neg.mpr hlt)
  refine ⟨hneg_flow, ?_⟩
  let c : ℝ := p.ε * p.η * p.k_w * (p.x_req - p.xStar_max)
  have hc : 0 < c := mul_pos (mul_pos (mul_pos p.hε p.hη) p.hkw) hgap
  have hanti : AntitoneOn (fun t => θ t * Real.exp (c * t)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro t ht
      exact ((hODE t ht).continuousAt.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hhexp : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * t) * c) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
      exact ((hODE t ht.le).fun_mul hhexp).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hhexp : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * t) * c) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
      have hprod := (hODE t ht.le).fun_mul hhexp
      rw [hprod.deriv, p.slowField_on_M0]
      have hle : p.xStar (θ t) - p.x_req ≤ -(p.x_req - p.xStar_max) := by
        linarith [p.xStar_le_max (hθ_nonneg t ht.le)]
      have hfac : 0 ≤ p.ε * p.η * p.k_w * θ t :=
        mul_nonneg (mul_nonneg (mul_nonneg p.hε.le p.hη.le) p.hkw.le) (hθ_nonneg t ht.le)
      have hcalc : p.ε * p.η * p.k_w * θ t * (p.xStar (θ t) - p.x_req) * Real.exp (c * t) +
          θ t * (Real.exp (c * t) * c) =
          Real.exp (c * t) * (p.ε * p.η * p.k_w * θ t *
            (p.xStar (θ t) - p.x_req + (p.x_req - p.xStar_max))) := by
        dsimp only [c]; ring
      rw [hcalc]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos hfac (by linarith))
  have hbound : ∀ t ≥ 0, θ t ≤ θ 0 * Real.exp (-c * t) := by
    intro t ht
    have hle := hanti (le_refl (0 : ℝ)) ht ht
    simp only [mul_zero, Real.exp_zero, mul_one] at hle
    calc
      θ t = (θ t * Real.exp (c * t)) * Real.exp (-c * t) := by
        rw [mul_assoc, ← Real.exp_add]
        have hz : c * t + -c * t = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
      _ ≤ θ 0 * Real.exp (-c * t) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have htend0 : Tendsto (fun t : ℝ => θ 0 * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    simpa using tendsto_const_nhds.mul h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
    (eventually_ge_atTop 0 |>.mono fun t ht => hθ_nonneg t ht)
    (eventually_ge_atTop 0 |>.mono fun t ht => hbound t ht)

/-- Full 2D system subcritical extinction: EVEN WITHOUT the `ε → 0` approximation, for ANY
`ε > 0`, if `μ_v(s) < 1` then every nonnegative 2D solution `(x(t), θ(t))` of Eqs. (7)–(8)
with `R_ext = 0` satisfies `θ(t) → 0`. -/
theorem subcritical_full_2D_collapse (p : ProtocellParams) (hsub : p.μ_v < 1)
    {x θ : ℝ → ℝ} (_hx_nonneg : ∀ t ≥ 0, 0 ≤ x t) (hθ_nonneg : ∀ t ≥ 0, 0 ≤ θ t)
    (hxODE : ∀ t ≥ 0, HasDerivAt x (p.fastField (x t) (θ t)) t)
    (hθODE : ∀ t ≥ 0, HasDerivAt θ (p.slowField 0 (x t) (θ t)) t) :
    Tendsto θ atTop (𝓝 0) := by
  have hs : p.s < p.s_crit := p.μ_v_lt_one_iff.mp hsub
  have hsum_pos : 0 < (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
    have hp : 0 < √p.d_x + √(p.k_w * p.K_M) := by
      positivity [Real.sqrt_pos.mpr p.hdx, Real.sqrt_pos.mpr (mul_pos p.hkw p.hKM)]
    exact pow_pos hp 2
  have hgap : 0 < p.x_req - p.xStar_max := by
    rw [← neg_sub, neg_pos, p.xStar_max_sub_xReq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hs) hsum_pos
  let A : ℝ := max 0 (x 0 - p.xStar_max)
  have hA : 0 ≤ A := le_max_left _ _
  let X : ℝ → ℝ := fun t => p.xStar_max + A * Real.exp (-p.d_x * t)
  -- Step 1: For every `δ > 0` and `t ≥ 0`, `x t ≤ X t + δ`
  have hx_le_X_plus : ∀ δ > 0, ∀ t ≥ 0, x t ≤ X t + δ := by
    intro δ hδ t ht
    by_contra! hgt
    let Xd : ℝ → ℝ := fun u => X u + δ
    let S : Set ℝ := {u ∈ Set.Icc 0 t | x u ≤ Xd u}
    have h0S : (0 : ℝ) ∈ S := by
      refine ⟨⟨le_rfl, ht⟩, ?_⟩
      dsimp only [Xd, X, A]
      rw [mul_zero, Real.exp_zero, mul_one]
      linarith [le_max_right 0 (x 0 - p.xStar_max)]
    have hcont : ContinuousOn (fun u => x u - Xd u) (Set.Icc 0 t) := by
      intro u hu
      have hx_c := (hxODE u hu.1).continuousAt
      have hXd_c : ContinuousAt Xd u := by unfold Xd X; fun_prop
      exact (hx_c.sub hXd_c).continuousWithinAt
    have hclosed : IsClosed S := by
      have hsub_eq : S = (Set.Icc 0 t) ∩ (fun u => x u - Xd u) ⁻¹' Set.Iic 0 := by
        ext u
        simp [S]
      rw [hsub_eq]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddAbove S := ⟨t, fun _ hu => hu.1.2⟩
    let s₀ : ℝ := sSup S
    have hs₀_mem : s₀ ∈ S := hclosed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 (fun heq => by
      have := hs₀_mem.2
      rw [heq] at this
      exact hgt.not_ge this)
    have hgt_after : ∀ u ∈ Set.Ioo s₀ t, Xd u < x u := by
      intro u hu
      by_contra! hle
      have huS : u ∈ S := ⟨⟨le_trans hs₀_mem.1.1 hu.1.le, hu.2.le⟩, hle⟩
      exact hu.1.not_ge (le_csSup hS_bdd huS)
    have hs₀_eq : x s₀ = Xd s₀ := by
      refine le_antisymm hs₀_mem.2 ?_
      -- By continuity from the right on `(s₀, t]`, `Xd s₀ ≤ x s₀`
      have htend_rhs : Tendsto (fun u => x u - Xd u) (𝓝[>] s₀) (𝓝 (x s₀ - Xd s₀)) :=
        ((hxODE s₀ hs₀_mem.1.1).continuousAt.sub (by unfold Xd X; fun_prop)).tendsto.mono_left
          nhdsWithin_le_nhds
      have hev_pos : ∀ᶠ u in 𝓝[>] s₀, 0 ≤ x u - Xd u := by
        filter_upwards [Ioo_mem_nhdsGT hs₀_lt] with u hu
        exact sub_nonneg.mpr (hgt_after u hu).le
      have hge0 : 0 ≤ x s₀ - Xd s₀ := ge_of_tendsto htend_rhs hev_pos
      linarith
    have hXd_deriv : HasDerivAt Xd (-p.d_x * A * Real.exp (-p.d_x * s₀)) s₀ := by
      dsimp only [Xd, X]
      have hexp : HasDerivAt (fun u => Real.exp (-p.d_x * u)) (Real.exp (-p.d_x * s₀) * (-p.d_x)) s₀ := by
        simpa [mul_comm] using ((hasDerivAt_id s₀).const_mul (-p.d_x)).exp
      convert ((hasDerivAt_const s₀ p.xStar_max).fun_add (hexp.const_mul A)).fun_add
        (hasDerivAt_const s₀ δ) using 1
      ring
    have hdiff_deriv : HasDerivAt (fun u => x u - Xd u)
        (p.fastField (x s₀) (θ s₀) - (-p.d_x * A * Real.exp (-p.d_x * s₀))) s₀ :=
      (hxODE s₀ hs₀_mem.1.1).fun_sub hXd_deriv
    have hderiv_nonneg : 0 ≤ p.fastField (x s₀) (θ s₀) - (-p.d_x * A * Real.exp (-p.d_x * s₀)) := by
      have htend_slope : Tendsto (slope (fun u => x u - Xd u) s₀) (𝓝[>] s₀)
          (𝓝 (p.fastField (x s₀) (θ s₀) - (-p.d_x * A * Real.exp (-p.d_x * s₀)))) :=
        hdiff_deriv.tendsto_slope.mono_left (nhdsWithin_mono s₀ (fun _ hu => ne_of_gt hu))
      have hev_nonneg : ∀ᶠ u in 𝓝[>] s₀, 0 ≤ slope (fun u => x u - Xd u) s₀ u := by
        filter_upwards [Ioo_mem_nhdsGT hs₀_lt] with u hu
        rw [slope_def_field, hs₀_eq, sub_self, sub_zero]
        exact div_nonneg (sub_nonneg.mpr (hgt_after u hu).le) (sub_pos.mpr hu.1).le
      exact ge_of_tendsto htend_slope hev_nonneg
    have hderiv_neg : p.fastField (x s₀) (θ s₀) - (-p.d_x * A * Real.exp (-p.d_x * s₀)) < 0 := by
      have hθs₀ : 0 ≤ θ s₀ := hθ_nonneg s₀ hs₀_mem.1.1
      rw [p.fastField_eq_factor hθs₀, hs₀_eq]
      have hfac_lt : p.xStar (θ s₀) - Xd s₀ ≤ -(δ + A * Real.exp (-p.d_x * s₀)) := by
        have h1 : p.xStar (θ s₀) ≤ p.xStar_max := p.xStar_le_max hθs₀
        dsimp only [Xd, X]
        linarith
      have hcoef : p.d_x ≤ p.d_x + p.k_w * θ s₀ := by
        linarith [mul_nonneg p.hkw.le hθs₀]
      have hneg_rhs : -(δ + A * Real.exp (-p.d_x * s₀)) ≤ 0 := by
        have : 0 ≤ A * Real.exp (-p.d_x * s₀) := mul_nonneg hA (Real.exp_pos _).le
        linarith
      have hstep : (p.d_x + p.k_w * θ s₀) * (p.xStar (θ s₀) - Xd s₀) ≤
          p.d_x * -(δ + A * Real.exp (-p.d_x * s₀)) := by
        calc
          (p.d_x + p.k_w * θ s₀) * (p.xStar (θ s₀) - Xd s₀)
              ≤ (p.d_x + p.k_w * θ s₀) * -(δ + A * Real.exp (-p.d_x * s₀)) :=
            mul_le_mul_of_nonneg_left hfac_lt (p.denom2_pos hθs₀).le
          _ ≤ p.d_x * -(δ + A * Real.exp (-p.d_x * s₀)) := by
            have := mul_le_mul_of_nonpos_right hcoef hneg_rhs
            linarith
      linarith [mul_pos p.hdx hδ]
    linarith
  have hx_le_X : ∀ t ≥ 0, x t ≤ X t := fun t ht =>
    le_of_forall_pos_le_add fun δ hδ => hx_le_X_plus δ hδ t ht
  -- Step 2: Pick `T ≥ 0` such that for `t ≥ T`, `x t ≤ xStar_max + gap / 2 = x_req - gap / 2`
  have hX_tend : Tendsto X atTop (𝓝 p.xStar_max) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-p.d_x * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr p.hdx))
    simpa [X] using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  have hev_X : ∀ᶠ t in atTop, X t ≤ p.xStar_max + (p.x_req - p.xStar_max) / 2 :=
    hX_tend.eventually (ge_mem_nhds (by linarith [hgap]))
  rw [eventually_atTop] at hev_X
  rcases hev_X with ⟨T₀, hT₀⟩
  let T : ℝ := max 0 T₀
  have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
  let δ₂ : ℝ := (p.x_req - p.xStar_max) / 2
  have hδ₂ : 0 < δ₂ := half_pos hgap
  have hx_below : ∀ t ≥ T, x t ≤ p.x_req - δ₂ := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hT_nonneg ht
    have hX := hT₀ t (le_trans (le_max_right 0 T₀) ht)
    have h1 := hx_le_X t ht0
    dsimp only [δ₂] at *
    linarith
  -- Step 3: For `t ≥ T`, `θ'(t) ≤ -c₂ * θ(t)` where `c₂ = ε * η * k_w * δ₂ > 0`, so `θ(t) → 0`
  let c₂ : ℝ := p.ε * p.η * p.k_w * δ₂
  have hc₂ : 0 < c₂ := mul_pos (mul_pos (mul_pos p.hε p.hη) p.hkw) hδ₂
  have hanti : AntitoneOn (fun t => θ t * Real.exp (c₂ * (t - T))) (Set.Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · intro t ht
      have ht0 : 0 ≤ t := le_trans hT_nonneg ht
      exact ((hθODE t ht0).continuousAt.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_trans hT_nonneg ht.le
      have hexp : HasDerivAt (fun u => Real.exp (c₂ * (u - T)))
          (Real.exp (c₂ * (t - T)) * c₂) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).sub_const T).const_mul c₂).exp
      exact ((hθODE t ht0).fun_mul hexp).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_trans hT_nonneg ht.le
      have hexp : HasDerivAt (fun u => Real.exp (c₂ * (u - T)))
          (Real.exp (c₂ * (t - T)) * c₂) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).sub_const T).const_mul c₂).exp
      have hprod := (hθODE t ht0).fun_mul hexp
      rw [hprod.deriv]
      unfold slowField
      have hxr : p.η * p.k_w * θ t * x t - p.γ * θ t + 0 =
          p.η * p.k_w * θ t * (x t - p.x_req) := by
        unfold x_req
        field_simp [p.hη.ne', p.hkw.ne']
        ring
      rw [hxr]
      have hle_x : x t - p.x_req ≤ -δ₂ := by linarith [hx_below t ht.le]
      have hcalc : p.ε * (p.η * p.k_w * θ t * (x t - p.x_req)) * Real.exp (c₂ * (t - T)) +
          θ t * (Real.exp (c₂ * (t - T)) * c₂) =
          Real.exp (c₂ * (t - T)) * (p.ε * p.η * p.k_w * θ t * (x t - p.x_req + δ₂)) := by
        dsimp only [c₂]; ring
      rw [hcalc]
      have hfac : 0 ≤ p.ε * p.η * p.k_w * θ t :=
        mul_nonneg (mul_nonneg (mul_nonneg p.hε.le p.hη.le) p.hkw.le) (hθ_nonneg t ht0)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos hfac (by linarith))
  have hbound : ∀ t ≥ T, θ t ≤ θ T * Real.exp (-c₂ * (t - T)) := by
    intro t ht
    have hle := hanti (le_refl T) ht ht
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
    calc
      θ t = (θ t * Real.exp (c₂ * (t - T))) * Real.exp (-c₂ * (t - T)) := by
        rw [mul_assoc, ← Real.exp_add]
        have hz : c₂ * (t - T) + -c₂ * (t - T) = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
      _ ≤ θ T * Real.exp (-c₂ * (t - T)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have htend0 : Tendsto (fun t : ℝ => θ T * Real.exp (-c₂ * (t - T))) atTop (𝓝 0) := by
    have hsub_top : Tendsto (fun t : ℝ => t - T) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun t : ℝ => Real.exp (-c₂ * (t - T))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₂)).comp hsub_top)
    simpa using tendsto_const_nhds.mul h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
    (eventually_ge_atTop T |>.mono fun t ht => hθ_nonneg t (le_trans hT_nonneg ht))
    (eventually_ge_atTop T |>.mono fun t ht => hbound t ht)

/-- **Subcritical Sign Separation in Proposition 2.5(3)**:
With `K_M = 1, d_x = 4, k_w = 1, γ = 1, η = 1, s = 1/2`, we have `μ_v(s) = 1/18 < 1`,
showing that the discriminant of Eq. (13) can still be positive (`Δ(s) = 17/4 > 0`) with
two negative real roots; hence the viability statement properly excludes nonnegative roots. -/
theorem subcritical_real_roots_counterexample :
    ∃ p : ProtocellParams, p.μ_v < 1 ∧ 0 < p.disc ∧ ∃ θ : ℝ, θ < 0 ∧ p.quadPoly θ = 0 := by
  let p : ProtocellParams :=
    { K_M := 1, d_x := 4, k_w := 1, η := 1, γ := 1, s := 1 / 2, ε := 1 / 100
      hKM := by norm_num, hdx := by norm_num, hkw := by norm_num,
      hη := by norm_num, hγ := by norm_num, hs := by norm_num, hε := by norm_num }
  refine ⟨p, ?_, ?_, ?_⟩
  · have hsc : p.s_crit = 9 := by
      unfold ProtocellParams.s_crit ProtocellParams.x_req
      have h4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 : √(1 : ℝ) = 1 := Real.sqrt_one
      dsimp only [p]
      norm_num [h4, h1]
    unfold ProtocellParams.μ_v
    rw [hsc]
    dsimp only [p]
    norm_num
  · unfold ProtocellParams.disc
    dsimp only [p]
    norm_num
  · refine ⟨(-9 + √17) / 4, ?_, ?_⟩
    · have h17 : √(17 : ℝ) < 5 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    · unfold ProtocellParams.quadPoly
      dsimp only [p]
      have hsq : (√(17 : ℝ)) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [show (√17) ^ 2 = 17 from hsq]
      norm_num

/-! ### Proposition 2.5(3), Supercritical (`μ_v > 1`): Roots, Ordering, and Stability -/

theorem supercritical_disc_pos (p : ProtocellParams) (hsup : 1 < p.μ_v) : 0 < p.disc := by
  have hs : p.s_crit < p.s := p.μ_v_gt_one_iff.mp hsup
  have h1 : p.η * p.k_w * (p.s_crit - p.s) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos p.hη p.hkw) (sub_neg.mpr hs)
  have hle : p.γ * (√p.d_x - √(p.k_w * p.K_M)) ^ 2 < p.η * p.k_w * p.s := by
    have hsc : p.η * p.k_w * p.s_crit = p.γ * (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
      unfold s_crit x_req
      field_simp [p.hη.ne', p.hkw.ne']
    have hsq_le : (√p.d_x - √(p.k_w * p.K_M)) ^ 2 ≤ (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
      have hp1 : 0 ≤ √p.d_x := Real.sqrt_nonneg _
      have hp2 : 0 ≤ √(p.k_w * p.K_M) := Real.sqrt_nonneg _
      nlinarith [mul_nonneg hp1 hp2]
    have hlt : p.η * p.k_w * p.s_crit < p.η * p.k_w * p.s :=
      mul_lt_mul_of_pos_left hs (mul_pos p.hη p.hkw)
    nlinarith [p.hγ]
  have h2 : p.γ * (√p.d_x - √(p.k_w * p.K_M)) ^ 2 - p.η * p.k_w * p.s < 0 := sub_neg.mpr hle
  rw [p.disc_eq_factor]
  exact mul_pos_of_neg_of_neg h1 h2

theorem supercritical_linear_coeff_pos (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    0 < p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) := by
  have hs : p.s_crit < p.s := p.μ_v_gt_one_iff.mp hsup
  have hsc : p.η * p.k_w * p.s_crit = p.γ * (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
    unfold s_crit x_req
    field_simp [p.hη.ne', p.hkw.ne']
  have hsq_dx : (√p.d_x) ^ 2 = p.d_x := Real.sq_sqrt p.hdx.le
  have hsq_kwKM : (√(p.k_w * p.K_M)) ^ 2 = p.k_w * p.K_M :=
    Real.sq_sqrt (mul_nonneg p.hkw.le p.hKM.le)
  have hge : p.d_x + p.k_w * p.K_M ≤ (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
    have hp1 : 0 ≤ √p.d_x := Real.sqrt_nonneg _
    have hp2 : 0 ≤ √(p.k_w * p.K_M) := Real.sqrt_nonneg _
    nlinarith [mul_nonneg hp1 hp2]
  have hlt : p.η * p.k_w * p.s_crit < p.η * p.k_w * p.s :=
    mul_lt_mul_of_pos_left hs (mul_pos p.hη p.hkw)
  nlinarith [p.hγ]

theorem quadPoly_at_θ_crit (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    p.quadPoly p.θ_crit = 0 := by
  have hdisc : 0 ≤ p.disc := (p.supercritical_disc_pos hsup).le
  have hsq : (√(p.disc)) ^ 2 = p.disc := Real.sq_sqrt hdisc
  have hden : 2 * p.γ * p.k_w ≠ 0 := by positivity [p.hγ, p.hkw]
  have hdisc_def : p.disc =
      (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) ^ 2 -
        4 * p.γ ^ 2 * p.d_x * p.k_w * p.K_M := rfl
  have hnum : p.γ * p.k_w * (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) - √(p.disc)) ^ 2 +
      (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) *
        (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) - √(p.disc)) * (2 * p.γ * p.k_w) +
      p.γ * p.d_x * p.K_M * (2 * p.γ * p.k_w) ^ 2 = 0 := by
    calc
      _ = p.γ * p.k_w * ((√(p.disc)) ^ 2 - p.disc) := by rw [hdisc_def]; ring
      _ = 0 := by rw [hsq, sub_self, mul_zero]
  have hscaled : p.quadPoly p.θ_crit * (2 * p.γ * p.k_w) ^ 2 = 0 := by
    unfold quadPoly θ_crit
    calc
      (p.γ * p.k_w * ((p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) - √(p.disc)) / (2 * p.γ * p.k_w)) ^ 2 +
        (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) *
          ((p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) - √(p.disc)) / (2 * p.γ * p.k_w)) +
        p.γ * p.d_x * p.K_M) * (2 * p.γ * p.k_w) ^ 2
          = p.γ * p.k_w * (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) - √(p.disc)) ^ 2 +
              (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) *
                (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) - √(p.disc)) * (2 * p.γ * p.k_w) +
              p.γ * p.d_x * p.K_M * (2 * p.γ * p.k_w) ^ 2 := by
            field_simp [hden, p.hγ.ne', p.hkw.ne']
      _ = 0 := hnum
  exact (mul_eq_zero.mp hscaled).resolve_right (pow_ne_zero 2 hden)

theorem quadPoly_at_θ_DKS (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    p.quadPoly p.θ_DKS = 0 := by
  have hdisc : 0 ≤ p.disc := (p.supercritical_disc_pos hsup).le
  have hsq : (√(p.disc)) ^ 2 = p.disc := Real.sq_sqrt hdisc
  have hden : 2 * p.γ * p.k_w ≠ 0 := by positivity [p.hγ, p.hkw]
  have hdisc_def : p.disc =
      (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) ^ 2 -
        4 * p.γ ^ 2 * p.d_x * p.k_w * p.K_M := rfl
  have hnum : p.γ * p.k_w * (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) + √(p.disc)) ^ 2 +
      (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) *
        (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) + √(p.disc)) * (2 * p.γ * p.k_w) +
      p.γ * p.d_x * p.K_M * (2 * p.γ * p.k_w) ^ 2 = 0 := by
    calc
      _ = p.γ * p.k_w * ((√(p.disc)) ^ 2 - p.disc) := by rw [hdisc_def]; ring
      _ = 0 := by rw [hsq, sub_self, mul_zero]
  have hscaled : p.quadPoly p.θ_DKS * (2 * p.γ * p.k_w) ^ 2 = 0 := by
    unfold quadPoly θ_DKS
    calc
      (p.γ * p.k_w * ((p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) + √(p.disc)) / (2 * p.γ * p.k_w)) ^ 2 +
        (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) *
          ((p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) + √(p.disc)) / (2 * p.γ * p.k_w)) +
        p.γ * p.d_x * p.K_M) * (2 * p.γ * p.k_w) ^ 2
          = p.γ * p.k_w * (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) + √(p.disc)) ^ 2 +
              (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) *
                (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) + √(p.disc)) * (2 * p.γ * p.k_w) +
              p.γ * p.d_x * p.K_M * (2 * p.γ * p.k_w) ^ 2 := by
            field_simp [hden, p.hγ.ne', p.hkw.ne']
      _ = 0 := hnum
  exact (mul_eq_zero.mp hscaled).resolve_right (pow_ne_zero 2 hden)

theorem θ_crit_pos (p : ProtocellParams) (hsup : 1 < p.μ_v) : 0 < p.θ_crit := by
  have hlin : 0 < p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) :=
    p.supercritical_linear_coeff_pos hsup
  have hdisc_pos : 0 < p.disc := p.supercritical_disc_pos hsup
  have hlt_sq : p.disc < (p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M)) ^ 2 := by
    unfold disc
    have h4 : 0 < 4 * p.γ ^ 2 * p.d_x * p.k_w * p.K_M := by positivity [p.hγ, p.hdx, p.hkw, p.hKM]
    nlinarith
  have hsqrt_lt : √(p.disc) < p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) := by
    rw [Real.sqrt_lt' hlin]
    exact hlt_sq
  unfold θ_crit
  exact div_pos (sub_pos.mpr hsqrt_lt) (by positivity [p.hγ, p.hkw])

theorem θ_crit_mul_θ_DKS (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    p.θ_crit * p.θ_DKS = p.d_x * p.K_M / p.k_w := by
  have hdisc : 0 ≤ p.disc := (p.supercritical_disc_pos hsup).le
  have hsq : (√(p.disc)) ^ 2 = p.disc := Real.sq_sqrt hdisc
  unfold θ_crit θ_DKS
  have hden : 2 * p.γ * p.k_w ≠ 0 := by positivity [p.hγ, p.hkw]
  have hdisc_def : p.disc =
      (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) ^ 2 -
        4 * p.γ ^ 2 * p.d_x * p.k_w * p.K_M := rfl
  calc
    ((p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) - √(p.disc)) / (2 * p.γ * p.k_w)) *
        ((p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) + √(p.disc)) / (2 * p.γ * p.k_w))
        = ((p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M)) ^ 2 - (√(p.disc)) ^ 2) /
            (2 * p.γ * p.k_w) ^ 2 := by ring
    _ = (4 * p.γ ^ 2 * p.d_x * p.k_w * p.K_M) / (2 * p.γ * p.k_w) ^ 2 := by
          rw [hsq, hdisc_def]; ring_nf
    _ = p.d_x * p.K_M / p.k_w := by field_simp [p.hγ.ne', p.hkw.ne']; ring

theorem quadPoly_at_θ_max_neg (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    p.quadPoly p.θ_max < 0 := by
  have hs : p.s_crit < p.s := p.μ_v_gt_one_iff.mp hsup
  have hmax_gt : p.x_req < p.xStar p.θ_max := by
    rw [p.xStar_at_θ_max_eq, ← sub_pos, p.xStar_max_sub_xReq]
    have hsum_pos : 0 < (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
      have hp : 0 < √p.d_x + √(p.k_w * p.K_M) := by
        positivity [Real.sqrt_pos.mpr p.hdx, Real.sqrt_pos.mpr (mul_pos p.hkw p.hKM)]
      exact pow_pos hp 2
    exact div_pos (sub_pos.mpr hs) hsum_pos
  exact (p.xStar_gt_xReq_iff p.θ_max_pos.le).mp hmax_gt

/-- Exact root ordering in Proposition 2.5(3): `0 < θ_crit(s) < θ_max < θ_DKS(s)`. -/
theorem supercritical_root_ordering (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    0 < p.θ_crit ∧ p.θ_crit < p.θ_max ∧ p.θ_max < p.θ_DKS := by
  have hcrit_pos : 0 < p.θ_crit := p.θ_crit_pos hsup
  have hdisc_pos : 0 < p.disc := p.supercritical_disc_pos hsup
  have hcrit_lt_DKS : p.θ_crit < p.θ_DKS := by
    unfold θ_crit θ_DKS
    have hsqrt_pos : 0 < √(p.disc) := Real.sqrt_pos.mpr hdisc_pos
    have hden : 0 < 2 * p.γ * p.k_w := by positivity [p.hγ, p.hkw]
    exact div_lt_div_of_pos_right (by linarith) hden
  have hprod : p.θ_crit * p.θ_DKS = p.θ_max ^ 2 := by
    rw [p.θ_crit_mul_θ_DKS hsup]
    unfold θ_max
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg p.hdx.le p.hKM.le) p.hkw.le)]
  have hDKS_pos : 0 < p.θ_DKS := lt_trans hcrit_pos hcrit_lt_DKS
  have hcrit_lt_max : p.θ_crit < p.θ_max := by
    have hsq : p.θ_crit ^ 2 < p.θ_max ^ 2 := by
      rw [← hprod, sq]
      exact mul_lt_mul_of_pos_left hcrit_lt_DKS hcrit_pos
    nlinarith [hcrit_pos, p.θ_max_pos]
  have hmax_lt_DKS : p.θ_max < p.θ_DKS := by
    have hsq : p.θ_max ^ 2 < p.θ_DKS ^ 2 := by
      rw [← hprod, sq]
      exact mul_lt_mul_of_pos_right hcrit_lt_DKS hDKS_pos
    nlinarith [hDKS_pos, p.θ_max_pos]
  exact ⟨hcrit_pos, hcrit_lt_max, hmax_lt_DKS⟩

theorem xStar_at_θ_crit (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    p.xStar p.θ_crit = p.x_req :=
  (p.xStar_eq_xReq_iff (p.θ_crit_pos hsup).le).mpr (p.quadPoly_at_θ_crit hsup)

theorem xStar_at_θ_DKS (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    p.xStar p.θ_DKS = p.x_req := by
  have hDKS_pos : 0 < p.θ_DKS :=
    lt_trans p.θ_max_pos (p.supercritical_root_ordering hsup).2.2
  exact (p.xStar_eq_xReq_iff hDKS_pos.le).mpr (p.quadPoly_at_θ_DKS hsup)

/-- Reduced ODE stability on `M_0`: `g(θ) = θ (x*(θ) - x_req)` has `g'(θ_crit) > 0`
(unstable repeller) and `g'(θ_DKS) < 0` (asymptotically stable attractor). -/
theorem reduced_stability_derivatives (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    let g : ℝ → ℝ := fun θ => θ * (p.xStar θ - p.x_req)
    HasDerivAt g (p.θ_crit * p.dxStar p.θ_crit) p.θ_crit ∧
      0 < p.θ_crit * p.dxStar p.θ_crit ∧
    HasDerivAt g (p.θ_DKS * p.dxStar p.θ_DKS) p.θ_DKS ∧
      p.θ_DKS * p.dxStar p.θ_DKS < 0 := by
  intro g
  rcases p.supercritical_root_ordering hsup with ⟨hcrit_pos, hcrit_lt_max, hmax_lt_DKS⟩
  have hDKS_pos : 0 < p.θ_DKS := lt_trans p.θ_max_pos hmax_lt_DKS
  have hg_crit : HasDerivAt g (p.θ_crit * p.dxStar p.θ_crit) p.θ_crit := by
    have h1 := (hasDerivAt_id p.θ_crit).fun_mul ((p.xStar_hasDerivAt hcrit_pos.le).sub_const p.x_req)
    simpa [g, p.xStar_at_θ_crit hsup] using h1
  have hg_DKS : HasDerivAt g (p.θ_DKS * p.dxStar p.θ_DKS) p.θ_DKS := by
    have h1 := (hasDerivAt_id p.θ_DKS).fun_mul ((p.xStar_hasDerivAt hDKS_pos.le).sub_const p.x_req)
    simpa [g, p.xStar_at_θ_DKS hsup] using h1
  refine ⟨hg_crit, ?_, hg_DKS, ?_⟩
  · exact mul_pos hcrit_pos (p.dxStar_pos_of_lt hcrit_pos.le hcrit_lt_max)
  · exact mul_neg_of_pos_of_neg hDKS_pos (p.dxStar_neg_of_gt hmax_lt_DKS)

/-! ### Proposition 2.5(4): Jacobian, Eigenvalues, Eigenvector, and Separatrix (Eqs. 16–17) -/

/-- Matrix `J(P_saddle)` from Eq. (17). -/
def saddleJacobian (p : ProtocellParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-(p.d_x + p.k_w * p.θ_crit), (p.d_x + p.k_w * p.θ_crit) * p.dxStar p.θ_crit],
    ![p.ε * p.η * p.k_w * p.θ_crit, 0]]

/-- Matrix `J(P_DKS)` at the DKS attractor `(x_req, θ_DKS)`. -/
def dksJacobian (p : ProtocellParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-(p.d_x + p.k_w * p.θ_DKS), (p.d_x + p.k_w * p.θ_DKS) * p.dxStar p.θ_DKS],
    ![p.ε * p.η * p.k_w * p.θ_DKS, 0]]

/-- Exact multivariable Fréchet derivative verification of Eq. (17) at `P_saddle = (x_req, θ_crit)`. -/
theorem vectorField_hasFDerivAt_saddle (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    let V : ℝ × ℝ → ℝ × ℝ := fun z => (p.fastField z.1 z.2, p.slowField 0 z.1 z.2)
    let a : ℝ := p.d_x + p.k_w * p.θ_crit
    let b : ℝ := a * p.dxStar p.θ_crit
    let c : ℝ := p.ε * p.η * p.k_w * p.θ_crit
    let Jlin : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((-a • ContinuousLinearMap.fst ℝ ℝ ℝ) + (b • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ)
    HasFDerivAt V Jlin (p.x_req, p.θ_crit) := by
  intro V a b c Jlin
  have hcrit_pos : 0 < p.θ_crit := p.θ_crit_pos hsup
  have h1 : p.K_M + p.θ_crit ≠ 0 := (p.denom1_pos hcrit_pos.le).ne'
  have h2 : p.d_x + p.k_w * p.θ_crit ≠ 0 := (p.denom2_pos hcrit_pos.le).ne'
  -- First component: `fastField z.1 z.2 = p.s * z.2 / (p.K_M + z.2) - p.d_x * z.1 - p.k_w * z.2 * z.1`
  have hf_fst : HasFDerivAt (fun z : ℝ × ℝ => p.fastField z.1 z.2)
      ((-a • ContinuousLinearMap.fst ℝ ℝ ℝ) + (b • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (p.x_req, p.θ_crit) := by
    have hsnd : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (p.x_req, p.θ_crit) :=
      hasFDerivAt_snd
    have h_imp : HasFDerivAt (fun z : ℝ × ℝ => p.s * z.2 / (p.K_M + z.2))
        ((p.s * p.K_M / (p.K_M + p.θ_crit) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (p.x_req, p.θ_crit) := by
      have h1d : HasDerivAt (fun θ => p.s * θ / (p.K_M + θ))
          (p.s * p.K_M / (p.K_M + p.θ_crit) ^ 2) p.θ_crit := by
        have hnum : HasDerivAt (fun θ => p.s * θ) p.s p.θ_crit := by
          simpa using (hasDerivAt_id p.θ_crit).const_mul p.s
        have hden : HasDerivAt (fun θ => p.K_M + θ) 1 p.θ_crit := by
          simpa using (hasDerivAt_const p.θ_crit p.K_M).fun_add (hasDerivAt_id p.θ_crit)
        convert hnum.fun_div hden h1 using 1
        field_simp [h1]
        ring
      exact h1d.comp_hasFDerivAt (p.x_req, p.θ_crit) hsnd
    have hfst : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (p.x_req, p.θ_crit) :=
      hasFDerivAt_fst
    have h_dx : HasFDerivAt (fun z : ℝ × ℝ => p.d_x * z.1)
        (p.d_x • ContinuousLinearMap.fst ℝ ℝ ℝ) (p.x_req, p.θ_crit) :=
      hfst.const_mul p.d_x
    have h_kw : HasFDerivAt (fun z : ℝ × ℝ => p.k_w * z.2 * z.1)
        ((p.k_w * p.θ_crit) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.k_w * p.x_req) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p.x_req, p.θ_crit) := by
      have hz2 := hsnd.const_mul p.k_w
      refine (hz2.fun_mul hfst).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [smul_eq_mul]
      ring
    have hcomb := (h_imp.fun_sub h_dx).fun_sub h_kw
    refine hcomb.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hxeq : p.x_req = p.xStar p.θ_crit := (p.xStar_at_θ_crit hsup).symm
    have hden_ne : (p.K_M + p.θ_crit) ^ 2 * (p.d_x + p.k_w * p.θ_crit) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 h1) h2
    have hkey_mul :
        (p.s * p.K_M / (p.K_M + p.θ_crit) ^ 2 - p.k_w * p.xStar p.θ_crit) *
            ((p.K_M + p.θ_crit) ^ 2 * (p.d_x + p.k_w * p.θ_crit)) =
          b * ((p.K_M + p.θ_crit) ^ 2 * (p.d_x + p.k_w * p.θ_crit)) := by
      have hL1 : p.s * p.K_M / (p.K_M + p.θ_crit) ^ 2 *
          ((p.K_M + p.θ_crit) ^ 2 * (p.d_x + p.k_w * p.θ_crit)) =
          p.s * p.K_M * (p.d_x + p.k_w * p.θ_crit) := by
        calc
          p.s * p.K_M / (p.K_M + p.θ_crit) ^ 2 * ((p.K_M + p.θ_crit) ^ 2 * (p.d_x + p.k_w * p.θ_crit))
              = p.s * p.K_M * (p.d_x + p.k_w * p.θ_crit) *
                  ((p.K_M + p.θ_crit) ^ 2 / (p.K_M + p.θ_crit) ^ 2) := by ring
          _ = p.s * p.K_M * (p.d_x + p.k_w * p.θ_crit) := by
                rw [div_self (pow_ne_zero 2 h1), mul_one]
      have hL2 : p.k_w * p.xStar p.θ_crit *
          ((p.K_M + p.θ_crit) ^ 2 * (p.d_x + p.k_w * p.θ_crit)) =
          p.k_w * p.s * p.θ_crit * (p.K_M + p.θ_crit) := by
        unfold xStar
        calc
          p.k_w * (p.s * p.θ_crit / ((p.K_M + p.θ_crit) * (p.d_x + p.k_w * p.θ_crit))) *
              ((p.K_M + p.θ_crit) ^ 2 * (p.d_x + p.k_w * p.θ_crit))
              = p.k_w * p.s * p.θ_crit * (p.K_M + p.θ_crit) *
                  (((p.K_M + p.θ_crit) * (p.d_x + p.k_w * p.θ_crit)) /
                    ((p.K_M + p.θ_crit) * (p.d_x + p.k_w * p.θ_crit))) := by ring
          _ = p.k_w * p.s * p.θ_crit * (p.K_M + p.θ_crit) := by
                rw [div_self (mul_ne_zero h1 h2), mul_one]
      have hR : b * ((p.K_M + p.θ_crit) ^ 2 * (p.d_x + p.k_w * p.θ_crit)) =
          p.s * (p.d_x * p.K_M - p.k_w * p.θ_crit ^ 2) := by
        dsimp only [b, a]
        unfold dxStar
        calc
          (p.d_x + p.k_w * p.θ_crit) *
              (p.s * (p.d_x * p.K_M - p.k_w * p.θ_crit ^ 2) /
                ((p.K_M + p.θ_crit) * (p.d_x + p.k_w * p.θ_crit)) ^ 2) *
              ((p.K_M + p.θ_crit) ^ 2 * (p.d_x + p.k_w * p.θ_crit))
              = p.s * (p.d_x * p.K_M - p.k_w * p.θ_crit ^ 2) *
                  (((p.K_M + p.θ_crit) * (p.d_x + p.k_w * p.θ_crit)) ^ 2 /
                    ((p.K_M + p.θ_crit) * (p.d_x + p.k_w * p.θ_crit)) ^ 2) := by ring
          _ = p.s * (p.d_x * p.K_M - p.k_w * p.θ_crit ^ 2) := by
                rw [div_self (pow_ne_zero 2 (mul_ne_zero h1 h2)), mul_one]
      rw [sub_mul, hL1, hL2, hR]
      ring
    have hkey : p.s * p.K_M / (p.K_M + p.θ_crit) ^ 2 - p.k_w * p.xStar p.θ_crit = b :=
      mul_right_cancel₀ hden_ne hkey_mul
    rw [hxeq]
    calc
      p.s * p.K_M / (p.K_M + p.θ_crit) ^ 2 * v - p.d_x * u -
          (p.k_w * p.θ_crit * u + p.k_w * p.xStar p.θ_crit * v)
          = -(p.d_x + p.k_w * p.θ_crit) * u +
              (p.s * p.K_M / (p.K_M + p.θ_crit) ^ 2 - p.k_w * p.xStar p.θ_crit) * v := by ring
      _ = -a * u + b * v := by rw [hkey]
  -- Second component: `slowField 0 z.1 z.2 = p.ε * (p.η * p.k_w * z.2 * z.1 - p.γ * z.2)`
  have hf_snd : HasFDerivAt (fun z : ℝ × ℝ => p.slowField 0 z.1 z.2)
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ) (p.x_req, p.θ_crit) := by
    have hfst : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (p.x_req, p.θ_crit) :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (p.x_req, p.θ_crit) :=
      hasFDerivAt_snd
    have hmul : HasFDerivAt (fun z : ℝ × ℝ => p.η * p.k_w * z.2 * z.1)
        ((p.η * p.k_w * p.θ_crit) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.η * p.k_w * p.x_req) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p.x_req, p.θ_crit) := by
      have hz2 := hsnd.const_mul (p.η * p.k_w)
      refine (hz2.fun_mul hfst).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [smul_eq_mul]
      ring
    have hgam : HasFDerivAt (fun z : ℝ × ℝ => p.γ * z.2)
        (p.γ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p.x_req, p.θ_crit) :=
      hsnd.const_mul p.γ
    have hfull := (hmul.fun_sub hgam).const_mul p.ε
    have hfull' : HasFDerivAt (fun z : ℝ × ℝ => p.slowField 0 z.1 z.2)
        (p.ε • ((p.η * p.k_w * p.θ_crit) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.η * p.k_w * p.x_req) • ContinuousLinearMap.snd ℝ ℝ ℝ -
          p.γ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (p.x_req, p.θ_crit) := by
      convert hfull using 2
      unfold slowField
      ring
    refine hfull'.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    have hcancel : p.η * p.k_w * p.x_req - p.γ = 0 := by
      unfold x_req
      field_simp [p.hη.ne', p.hkw.ne']
      ring
    simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    dsimp only [c]
    have hv : p.η * p.k_w * p.x_req * v - p.γ * v = 0 := by
      calc
        p.η * p.k_w * p.x_req * v - p.γ * v = (p.η * p.k_w * p.x_req - p.γ) * v := by ring
        _ = 0 := by rw [hcancel, zero_mul]
    calc
      p.ε * (p.η * p.k_w * p.θ_crit * u + p.η * p.k_w * p.x_req * v - p.γ * v)
          = p.ε * (p.η * p.k_w * p.θ_crit * u) + p.ε * (p.η * p.k_w * p.x_req * v - p.γ * v) := by ring
      _ = p.ε * p.η * p.k_w * p.θ_crit * u := by rw [hv, mul_zero, add_zero]; ring
  exact hf_fst.prodMk hf_snd

/-- Determinant of `J(P_saddle)` is strictly negative for all `ε > 0`. -/
theorem saddleJacobian_det_neg (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    p.saddleJacobian.det =
      -p.ε * p.η * p.k_w * p.θ_crit * (p.d_x + p.k_w * p.θ_crit) * p.dxStar p.θ_crit ∧
      p.saddleJacobian.det < 0 := by
  rcases p.supercritical_root_ordering hsup with ⟨hcrit_pos, hcrit_lt_max, _⟩
  have hdet : p.saddleJacobian.det =
      -p.ε * p.η * p.k_w * p.θ_crit * (p.d_x + p.k_w * p.θ_crit) * p.dxStar p.θ_crit := by
    rw [Matrix.det_fin_two]
    simp only [saddleJacobian, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  have hpos_dx : 0 < p.dxStar p.θ_crit := p.dxStar_pos_of_lt hcrit_pos.le hcrit_lt_max
  have hpos_a : 0 < p.d_x + p.k_w * p.θ_crit := p.denom2_pos hcrit_pos.le
  have hpos_prod : 0 < p.ε * p.η * p.k_w * p.θ_crit * (p.d_x + p.k_w * p.θ_crit) *
      p.dxStar p.θ_crit := by
    positivity [p.hε, p.hη, p.hkw, hcrit_pos, hpos_a, hpos_dx]
  linarith

/-- Determinant of `J(P_DKS)` is strictly positive and its trace is strictly negative for all `ε > 0`. -/
theorem dksJacobian_stable (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    p.dksJacobian.trace < 0 ∧ 0 < p.dksJacobian.det := by
  rcases p.supercritical_root_ordering hsup with ⟨_, _, hmax_lt_DKS⟩
  have hDKS_pos : 0 < p.θ_DKS := lt_trans p.θ_max_pos hmax_lt_DKS
  have hneg_dx : p.dxStar p.θ_DKS < 0 := p.dxStar_neg_of_gt hmax_lt_DKS
  have hpos_a : 0 < p.d_x + p.k_w * p.θ_DKS := p.denom2_pos hDKS_pos.le
  constructor
  · rw [Matrix.trace_fin_two]
    simp only [dksJacobian, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    linarith
  · rw [Matrix.det_fin_two]
    simp only [dksJacobian, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdet : -(p.d_x + p.k_w * p.θ_DKS) * 0 -
        (p.d_x + p.k_w * p.θ_DKS) * p.dxStar p.θ_DKS * (p.ε * p.η * p.k_w * p.θ_DKS) =
        p.ε * p.η * p.k_w * p.θ_DKS * (p.d_x + p.k_w * p.θ_DKS) * (-p.dxStar p.θ_DKS) := by ring
    rw [hdet]
    positivity [p.hε, p.hη, p.hkw, hDKS_pos, hpos_a, neg_pos.mpr hneg_dx]

/-- Exact eigenvalues `λ_- < 0 < λ_+` of `J(P_saddle)` and their eigenvector / asymptotic bounds. -/
def saddleEigMinus (p : ProtocellParams) : ℝ :=
  let a := p.d_x + p.k_w * p.θ_crit
  let b := a * p.dxStar p.θ_crit
  let c := p.η * p.k_w * p.θ_crit
  (-a - √(a ^ 2 + 4 * p.ε * b * c)) / 2

def saddleEigPlus (p : ProtocellParams) : ℝ :=
  let a := p.d_x + p.k_w * p.θ_crit
  let b := a * p.dxStar p.θ_crit
  let c := p.η * p.k_w * p.θ_crit
  (-a + √(a ^ 2 + 4 * p.ε * b * c)) / 2

theorem saddle_eigenvalues_and_eigenvector (p : ProtocellParams) (hsup : 1 < p.μ_v) :
    let a := p.d_x + p.k_w * p.θ_crit
    let b := a * p.dxStar p.θ_crit
    let c := p.η * p.k_w * p.θ_crit
    p.saddleEigMinus < -a ∧
    0 < p.saddleEigPlus ∧
    p.saddleEigMinus ^ 2 + a * p.saddleEigMinus - p.ε * b * c = 0 ∧
    p.saddleEigPlus ^ 2 + a * p.saddleEigPlus - p.ε * b * c = 0 ∧
    p.saddleJacobian *ᵥ ![1, p.ε * c / p.saddleEigMinus] =
      p.saddleEigMinus • ![1, p.ε * c / p.saddleEigMinus] ∧
    |p.saddleEigMinus - (-a)| ≤ (b * c / a) * p.ε ∧
    |p.saddleEigPlus - p.ε * (b * c / a)| ≤ (b * c) ^ 2 / a ^ 3 * p.ε ^ 2 ∧
    |(p.ε * c / p.saddleEigMinus) - (-p.ε * (c / a))| ≤ (b * c ^ 2 / a ^ 3) * p.ε ^ 2 := by
  rcases p.supercritical_root_ordering hsup with ⟨hcrit_pos, hcrit_lt_max, _⟩
  intro a b c
  have ha : 0 < a := p.denom2_pos hcrit_pos.le
  have hb : 0 < b := mul_pos ha (p.dxStar_pos_of_lt hcrit_pos.le hcrit_lt_max)
  have hc : 0 < c := mul_pos (mul_pos p.hη p.hkw) hcrit_pos
  have h4εbc : 0 < 4 * p.ε * b * c := by positivity [p.hε, hb, hc]
  have hdisc_pos : 0 < a ^ 2 + 4 * p.ε * b * c := by positivity [ha, h4εbc]
  have hsq : (√(a ^ 2 + 4 * p.ε * b * c)) ^ 2 = a ^ 2 + 4 * p.ε * b * c :=
    Real.sq_sqrt hdisc_pos.le
  have ha_lt_sqrt : a < √(a ^ 2 + 4 * p.ε * b * c) := by
    rw [Real.lt_sqrt ha.le]
    linarith
  have hsqrt_le : √(a ^ 2 + 4 * p.ε * b * c) ≤ a + 2 * (b * c / a) * p.ε := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity [ha, hb, hc, p.hε], ?_⟩
    have hexp : (a + 2 * (b * c / a) * p.ε) ^ 2 =
        a ^ 2 + 4 * p.ε * b * c + 4 * (b * c / a) ^ 2 * p.ε ^ 2 := by
      field_simp [ha.ne']
      ring
    rw [hexp]
    nlinarith [sq_nonneg ((b * c / a) * p.ε)]
  have hm_lt : p.saddleEigMinus < -a := by
    unfold saddleEigMinus
    dsimp only
    linarith
  have hp_pos : 0 < p.saddleEigPlus := by
    unfold saddleEigPlus
    dsimp only
    linarith
  have hm_char : p.saddleEigMinus ^ 2 + a * p.saddleEigMinus - p.ε * b * c = 0 := by
    unfold saddleEigMinus
    dsimp only
    nlinarith [hsq]
  have hp_char : p.saddleEigPlus ^ 2 + a * p.saddleEigPlus - p.ε * b * c = 0 := by
    unfold saddleEigPlus
    dsimp only
    nlinarith [hsq]
  have hm_ne : p.saddleEigMinus ≠ 0 := by linarith
  have heigvec : p.saddleJacobian *ᵥ ![1, p.ε * c / p.saddleEigMinus] =
      p.saddleEigMinus • ![1, p.ε * c / p.saddleEigMinus] := by
    ext i
    match i with
    | 0 =>
      simp only [saddleJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      dsimp only [a, b, c] at hm_char ⊢
      field_simp [hm_ne]
      linarith [hm_char]
    | 1 =>
      simp only [saddleJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      dsimp only [c]
      field_simp [hm_ne]
      ring
  have hm_err : |p.saddleEigMinus - (-a)| ≤ (b * c / a) * p.ε := by
    have hneg : p.saddleEigMinus - (-a) < 0 := sub_neg.mpr hm_lt
    rw [abs_of_neg hneg]
    unfold saddleEigMinus
    dsimp only
    linarith
  have hp_err : |p.saddleEigPlus - p.ε * (b * c / a)| ≤ (b * c) ^ 2 / a ^ 3 * p.ε ^ 2 := by
    -- Exact identity: `λ_+ * (λ_+ + a) = ε * b * c`, so `λ_+ = ε*b*c / (a + λ_+)`,
    -- and `λ_+ - ε*b*c/a = -(ε*b*c) * λ_+ / (a * (a + λ_+))`.
    have hprod_eq : p.saddleEigPlus * (a + p.saddleEigPlus) = p.ε * b * c := by
      linarith [hp_char]
    have hdenom_gt : a < a + p.saddleEigPlus := by linarith
    have hdiff_eq : p.saddleEigPlus - p.ε * (b * c / a) =
        -(p.ε * b * c * p.saddleEigPlus) / (a * (a + p.saddleEigPlus)) := by
      have ha_ne : a ≠ 0 := ha.ne'
      have hap_ne : a + p.saddleEigPlus ≠ 0 := (lt_trans ha hdenom_gt).ne'
      calc
        p.saddleEigPlus - p.ε * (b * c / a)
            = (p.saddleEigPlus * (a + p.saddleEigPlus) * a -
                p.ε * b * c * (a + p.saddleEigPlus)) / (a * (a + p.saddleEigPlus)) := by
              field_simp [ha_ne, hap_ne]
        _ = (p.ε * b * c * a - p.ε * b * c * (a + p.saddleEigPlus)) /
              (a * (a + p.saddleEigPlus)) := by rw [hprod_eq]
        _ = -(p.ε * b * c * p.saddleEigPlus) / (a * (a + p.saddleEigPlus)) := by ring
    have hp_le : p.saddleEigPlus ≤ p.ε * (b * c / a) := by
      have hap_pos : 0 < a * (a + p.saddleEigPlus) := mul_pos ha (lt_trans ha hdenom_gt)
      have hnum_pos : 0 < p.ε * b * c * p.saddleEigPlus := mul_pos (by positivity [p.hε, hb, hc]) hp_pos
      have hnum_neg : -(p.ε * b * c * p.saddleEigPlus) < 0 := neg_lt_zero.mpr hnum_pos
      rw [← sub_nonpos, hdiff_eq]
      exact (div_neg_of_neg_of_pos hnum_neg hap_pos).le
    rw [abs_of_nonpos (sub_nonpos.mpr hp_le), hdiff_eq, neg_div, neg_neg]
    have hap_ge : a ^ 2 ≤ a * (a + p.saddleEigPlus) := by nlinarith
    calc
      p.ε * b * c * p.saddleEigPlus / (a * (a + p.saddleEigPlus))
          ≤ (p.ε * b * c * (p.ε * (b * c / a))) / a ^ 2 := by
        apply div_le_div₀
        · positivity [p.hε, hb, hc, ha]
        · exact mul_le_mul_of_nonneg_left hp_le (by positivity [p.hε, hb, hc])
        · exact sq_pos_of_pos ha
        · exact hap_ge
      _ = (b * c) ^ 2 / a ^ 3 * p.ε ^ 2 := by
        have ha_ne : a ≠ 0 := ha.ne'
        field_simp [ha_ne]
  have hslope_err : |(p.ε * c / p.saddleEigMinus) - (-p.ε * (c / a))| ≤
      (b * c ^ 2 / a ^ 3) * p.ε ^ 2 := by
    have ha_ne : a ≠ 0 := ha.ne'
    have hdiff : p.ε * c / p.saddleEigMinus - -p.ε * (c / a) =
        p.ε * c * (p.saddleEigMinus - (-a)) / (a * p.saddleEigMinus) := by
      field_simp [ha_ne, hm_ne]
      ring
    rw [hdiff, abs_div, abs_mul, abs_mul]
    have hεc_nonneg : 0 ≤ p.ε * c := (mul_pos p.hε hc).le
    have h_abs_den : a ^ 2 ≤ |a * p.saddleEigMinus| := by
      rw [abs_mul, abs_of_pos ha, abs_of_neg (by linarith)]
      nlinarith [ha, hm_lt]
    rw [abs_of_pos p.hε, abs_of_pos hc]
    calc
      p.ε * c * |p.saddleEigMinus - -a| / |a * p.saddleEigMinus|
          ≤ (p.ε * c * ((b * c / a) * p.ε)) / a ^ 2 := by
        apply div_le_div₀
        · positivity [p.hε, hb, hc, ha]
        · exact mul_le_mul_of_nonneg_left hm_err hεc_nonneg
        · exact sq_pos_of_pos ha
        · exact h_abs_den
      _ = (b * c ^ 2 / a ^ 3) * p.ε ^ 2 := by
        field_simp [ha_ne]
  exact ⟨hm_lt, hp_pos, hm_char, hp_char, heigvec, hm_err, hp_err, hslope_err⟩

/-- **Separatrix Check (Eq. 16 Verification & Exponent Correction)**:
1. Along the horizontal zero-order fast fiber `θ₀(x) ≡ θ_crit`, `f(x, θ_crit) = -(d_x + k_w θ_crit)(x - x_req)`
   and `g_θ(x, θ_crit) = ε η k_w θ_crit (x - x_req)`.
2. For the **corrected** linear ansatz `θ_true(x) = θ_crit - ε * (η k_w θ_crit / (d_x + k_w θ_crit)) * (x - x_req)`
   (denominator power `1`, NOT `2`), the invariance residual `θ_true'(x) * f(x, θ_true(x)) - g_θ(x, θ_true(x))`
   has **zero** `O(ε)` term (it is purely `O(ε^2)`!).
3. For the **paper's Eq. (16)** ansatz `θ_paper(x) = θ_crit - ε * (η k_w θ_crit / (d_x + k_w θ_crit)^2) * (x - x_req)`
   (denominator power `2`), the `O(ε)` invariance residual is nonzero whenever `d_x + k_w θ_crit ≠ 1` and `x ≠ x_req`! -/
theorem separatrix_first_order_residual_comparison (p : ProtocellParams) (hsup : 1 < p.μ_v)
    (x : ℝ) :
    let a : ℝ := p.d_x + p.k_w * p.θ_crit
    let c : ℝ := p.η * p.k_w * p.θ_crit
    let m_true : ℝ := -p.ε * (c / a)
    let m_paper : ℝ := -p.ε * (c / a ^ 2)
    let θ_true : ℝ := p.θ_crit + m_true * (x - p.x_req)
    let θ_paper : ℝ := p.θ_crit + m_paper * (x - p.x_req)
    -- 1. True slope cancels the O(ε) invariance residual identically:
    m_true * (-(a * (x - p.x_req))) - p.ε * c * (x - p.x_req) = 0 ∧
    -- 2. Paper Eq. (16) slope leaves a nonzero O(ε) invariance residual unless a = 1 or x = x_req:
    m_paper * (-(a * (x - p.x_req))) - p.ε * c * (x - p.x_req) =
      p.ε * c * (x - p.x_req) * (1 / a - 1) ∧
    -- 3. Moreover, along `θ_true`, `f(x, θ_true) = -a(x - x_req) + (dxStar term) = -a(x - x_req) + O(ε)`
    -- and the full invariance residual `m_true * fastField x θ_true - slowField 0 x θ_true` vanishes to order O(ε^2):
    ∃ C : ℝ, C = (c / a) * (p.dxStar p.θ_crit * a + c) ∧
      -- linearized residual around `(x_req, θ_crit)` is strictly O(ε^2) for `θ_true`,
      -- whereas for `θ_paper` it retains the `O(ε)` term `p.ε * c * (x - p.x_req) * (1 / a - 1)`:
      (m_true * (-a * (x - p.x_req) + (a * p.dxStar p.θ_crit) * (θ_true - p.θ_crit)) -
        p.ε * c * (x - p.x_req)) =
        p.ε ^ 2 * ((c / a) ^ 2 * (a * p.dxStar p.θ_crit)) * (x - p.x_req) ∧
      (m_paper * (-a * (x - p.x_req) + (a * p.dxStar p.θ_crit) * (θ_paper - p.θ_crit)) -
        p.ε * c * (x - p.x_req)) =
        p.ε * c * (x - p.x_req) * (1 / a - 1) +
          p.ε ^ 2 * ((c / a ^ 2) ^ 2 * (a * p.dxStar p.θ_crit)) * (x - p.x_req) := by
  have hcrit_pos : 0 < p.θ_crit := p.θ_crit_pos hsup
  have ha_ne : p.d_x + p.k_w * p.θ_crit ≠ 0 := (p.denom2_pos hcrit_pos.le).ne'
  intro a c m_true m_paper θ_true θ_paper
  have ha_ne' : a ≠ 0 := ha_ne
  refine ⟨?_, ?_, (c / a) * (p.dxStar p.θ_crit * a + c), rfl, ?_, ?_⟩
  · dsimp only [m_true]
    field_simp [ha_ne']
    ring

  · dsimp only [m_paper]
    field_simp [ha_ne']
  · dsimp only [θ_true, m_true]
    field_simp [ha_ne']
    ring

  · dsimp only [θ_paper, m_paper]
    field_simp [ha_ne']
    ring

/-! ### Corollary 2.7: Thermodynamic Power Balance & Effective Viability Potential Landscape -/

section Corollary26

open MeasureTheory intervalIntegral

/-- Structural free energy `G_θ = α_θ * θ`. -/
def G_theta (α_θ θ : ℝ) : ℝ := α_θ * θ

/-- Internal constraint fabrication power `P_int = α_θ * (η k_w θ x)`. -/
def P_int (p : ProtocellParams) (α_θ x θ : ℝ) : ℝ := α_θ * (p.η * p.k_w * θ * x)

/-- Constraint decay power `P_decay = α_θ * (γ θ)`. -/
def P_decay (p : ProtocellParams) (α_θ θ : ℝ) : ℝ := α_θ * (p.γ * θ)

/-- Exogenous maintenance power `P_ext = α_θ * R_ext`. -/
def P_ext (α_θ Rext : ℝ) : ℝ := α_θ * Rext

/-- Total metabolic work-channel power `P_met = μ_x * (k_w θ x)`. -/
def P_met (p : ProtocellParams) (μ_x x θ : ℝ) : ℝ := μ_x * (p.k_w * θ * x)

/-- Thermodynamic constraint-fabrication efficiency `η_th = α_θ η / μ_x`. -/
def eta_th (p : ProtocellParams) (α_θ μ_x : ℝ) : ℝ := α_θ * p.η / μ_x

/-- **Corollary 2.6 (Part 1 — Thermodynamic Power Balance)**:
Verifies `Ġ_θ = ε (P_int - P_decay + P_ext)`, `P_int = η_th P_met`, strict positive dissipation
`T Σ̇_work = (1 - η_th) P_met > 0` under `η_th < 1`, the DKS minimum metabolic floor
`P_met* = (μ_x γ / η) θ_DKS > 0`, and the automation contrast (`η = 0`). -/
theorem thermodynamic_power_balance (p : ProtocellParams)
    {α_θ μ_x : ℝ} (hα : 0 < α_θ) (hμ : 0 < μ_x) (hSecondLaw : p.eta_th α_θ μ_x < 1) :
    (∀ {x θ : ℝ → ℝ} {Rext t : ℝ},
      HasDerivAt θ (p.slowField Rext (x t) (θ t)) t →
      HasDerivAt (fun u => G_theta α_θ (θ u))
        (p.ε * (p.P_int α_θ (x t) (θ t) - p.P_decay α_θ (θ t) + P_ext α_θ Rext)) t) ∧
    (∀ x θ : ℝ, 0 < x → 0 < θ →
      p.P_int α_θ x θ = p.eta_th α_θ μ_x * p.P_met μ_x x θ ∧
      0 < (1 - p.eta_th α_θ μ_x) * p.P_met μ_x x θ) ∧
    (1 < p.μ_v →
      0 < G_theta α_θ p.θ_DKS ∧
      p.P_int α_θ p.x_req p.θ_DKS = p.P_decay α_θ p.θ_DKS ∧
      p.P_met μ_x p.x_req p.θ_DKS = (μ_x * p.γ / p.η) * p.θ_DKS ∧
      0 < p.P_met μ_x p.x_req p.θ_DKS) ∧
    (∀ θ₀ Rext : ℝ, 0 < θ₀ →
      α_θ * (0 * p.k_w * θ₀ * 0) = 0 ∧
      (p.ε * (0 - p.P_decay α_θ θ₀ + P_ext α_θ Rext) = 0 ↔ P_ext α_θ Rext = p.P_decay α_θ θ₀)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x θ Rext t hθ
    refine (hθ.const_mul α_θ).congr_deriv ?_
    unfold slowField P_int P_decay P_ext
    ring
  · intro x θ hx hθ
    have hPmet : 0 < p.P_met μ_x x θ := by
      unfold P_met
      positivity [hμ, p.hkw, hx, hθ]
    refine ⟨?_, mul_pos (sub_pos.mpr hSecondLaw) hPmet⟩
    unfold P_int eta_th P_met
    field_simp [hμ.ne']
  · intro hsup
    have hDKS : 0 < p.θ_DKS := lt_trans p.θ_max_pos (p.supercritical_root_ordering hsup).2.2
    have hG : 0 < G_theta α_θ p.θ_DKS := mul_pos hα hDKS
    have hbal : p.P_int α_θ p.x_req p.θ_DKS = p.P_decay α_θ p.θ_DKS := by
      unfold P_int P_decay x_req
      field_simp [p.hη.ne', p.hkw.ne']
    have hfloor : p.P_met μ_x p.x_req p.θ_DKS = (μ_x * p.γ / p.η) * p.θ_DKS := by
      unfold P_met x_req
      field_simp [p.hη.ne', p.hkw.ne']
    have hmet_pos : 0 < p.P_met μ_x p.x_req p.θ_DKS := by
      unfold P_met
      positivity [hμ, p.hkw, p.x_req_pos, hDKS]
    exact ⟨hG, hbal, hfloor, hmet_pos⟩
  · intro θ₀ Rext _
    refine ⟨by ring, ?_⟩
    rw [zero_sub, neg_add_eq_sub, mul_eq_zero]
    constructor
    · intro h
      rcases h with hε0 | hdiff
      · exact (p.hε.ne' hε0).elim
      · exact sub_eq_zero.mp hdiff
    · intro heq
      right
      exact sub_eq_zero.mpr heq

/-- Effective viability potential `V_auto(θ) = (1/2) γ θ^2 - R_ext θ` for automated devices (`η = 0`). -/
def V_auto (p : ProtocellParams) (Rext θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.γ * θ ^ 2 - Rext * θ

theorem V_auto_hasDerivAt (p : ProtocellParams) (Rext θ : ℝ) :
    HasDerivAt (p.V_auto Rext) (p.γ * θ - Rext) θ := by
  unfold V_auto
  have h1 : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * p.γ * u ^ 2) ((1 / 2 : ℝ) * p.γ * (2 * θ)) θ := by
    simpa using ((hasDerivAt_pow 2 θ).const_mul ((1 / 2 : ℝ) * p.γ))
  have h2 : HasDerivAt (fun u : ℝ => Rext * u) Rext θ := by
    simpa using (hasDerivAt_id θ).const_mul Rext
  convert h1.sub h2 using 1
  ring

/-- Automated potential `V_auto` is globally strictly convex with unique minimizer `R_ext / γ`. -/
theorem V_auto_strictConvex_and_unique_min (p : ProtocellParams) (Rext : ℝ) :
    StrictConvexOn ℝ Set.univ (p.V_auto Rext) ∧
    ∀ θ : ℝ, θ ≠ Rext / p.γ → p.V_auto Rext (Rext / p.γ) < p.V_auto Rext θ := by
  have hderiv_eq : deriv (p.V_auto Rext) = fun θ : ℝ => p.γ * θ - Rext := by
    ext θ
    exact (p.V_auto_hasDerivAt Rext θ).deriv
  have hconv : StrictConvexOn ℝ Set.univ (p.V_auto Rext) := by
    refine strictConvexOn_of_deriv2_pos convex_univ ?_ ?_
    · exact fun x _ => (p.V_auto_hasDerivAt Rext x).continuousAt.continuousWithinAt
    · intro x _
      have hd2 : HasDerivAt (deriv (p.V_auto Rext)) p.γ x := by
        rw [hderiv_eq]
        have hx : HasDerivAt (fun u : ℝ => p.γ * u) p.γ x := by
          simpa using (hasDerivAt_id x).const_mul p.γ
        exact hx.sub_const Rext
      simpa [Function.iterate_succ, Function.iterate_zero] using (hd2.deriv ▸ p.hγ)
  refine ⟨hconv, ?_⟩
  intro θ hne
  have hdiff_ne : θ - Rext / p.γ ≠ 0 := sub_ne_zero.mpr hne
  have hsq : 0 < (1 / 2 : ℝ) * p.γ * (θ - Rext / p.γ) ^ 2 :=
    mul_pos (mul_pos (by norm_num) p.hγ) (sq_pos_of_ne_zero hdiff_ne)
  have hid : p.V_auto Rext θ - p.V_auto Rext (Rext / p.γ) =
      (1 / 2 : ℝ) * p.γ * (θ - Rext / p.γ) ^ 2 := by
    unfold V_auto
    field_simp [p.hγ.ne']
    ring
  linarith

/-- Closed-form analytical work integral `∫ u in 0..θ, η k_w u x*(u)` on `M_0`. -/
def V_bio_work_integral (p : ProtocellParams) (θ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..θ, p.η * p.k_w * u * p.xStar u

/-- Effective viability potential `V_bio(θ)` on the slow manifold `M_0`. -/
def V_bio (p : ProtocellParams) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.γ * θ ^ 2 - p.V_bio_work_integral θ

/-- Elementary closed-form expression of `V_bio(θ)` using logarithms for `θ ≥ 0`. -/
def V_bio_closedForm (p : ProtocellParams) (θ : ℝ) : ℝ :=
  let integralPart :=
    if p.d_x = p.k_w * p.K_M then
      (1 / p.k_w) * (θ - 2 * p.K_M * Real.log (1 + θ / p.K_M) + p.K_M * θ / (p.K_M + θ))
    else
      θ / p.k_w +
        (p.K_M ^ 2 / (p.d_x - p.k_w * p.K_M)) * Real.log (1 + θ / p.K_M) -
        (p.d_x ^ 2 / (p.k_w ^ 2 * (p.d_x - p.k_w * p.K_M))) * Real.log (1 + p.k_w * θ / p.d_x)
  (1 / 2 : ℝ) * p.γ * θ ^ 2 - p.η * p.k_w * p.s * integralPart

private lemma workPart_hasDerivAt_of_gt (p : ProtocellParams) {u : ℝ}
    (huKM : 0 < p.K_M + u) (hudx : 0 < p.d_x + p.k_w * u) :
    HasDerivAt
      (fun t =>
        if p.d_x = p.k_w * p.K_M then
          (1 / p.k_w) * (t - 2 * p.K_M * Real.log (1 + t / p.K_M) + p.K_M * t / (p.K_M + t))
        else
          t / p.k_w +
            (p.K_M ^ 2 / (p.d_x - p.k_w * p.K_M)) * Real.log (1 + t / p.K_M) -
            (p.d_x ^ 2 / (p.k_w ^ 2 * (p.d_x - p.k_w * p.K_M))) * Real.log (1 + p.k_w * t / p.d_x))
      (u ^ 2 / ((p.K_M + u) * (p.d_x + p.k_w * u))) u := by
  have hlog1 : HasDerivAt (fun t => Real.log (1 + t / p.K_M)) (1 / (p.K_M + u)) u := by
    have harg_pos : 0 < 1 + u / p.K_M := by
      have : 1 + u / p.K_M = (p.K_M + u) / p.K_M := by field_simp [p.hKM.ne']
      rw [this]
      exact div_pos huKM p.hKM
    have harg : HasDerivAt (fun t => 1 + t / p.K_M) (1 / p.K_M) u := by
      simpa using ((hasDerivAt_id u).div_const p.K_M).const_add 1
    convert harg.log harg_pos.ne' using 1
    field_simp [p.hKM.ne', huKM.ne']
  by_cases hcase : p.d_x = p.k_w * p.K_M
  · have hfrac : HasDerivAt (fun t => p.K_M * t / (p.K_M + t)) (p.K_M ^ 2 / (p.K_M + u) ^ 2) u := by
      have hnum : HasDerivAt (fun t => p.K_M * t) p.K_M u := by
        simpa using (hasDerivAt_id u).const_mul p.K_M
      have hden : HasDerivAt (fun t => p.K_M + t) 1 u := by
        simpa using (hasDerivAt_id u).const_add p.K_M
      refine (hnum.div hden huKM.ne').congr_deriv ?_
      field_simp [huKM.ne']
      ring
    have hsum := (((hasDerivAt_id u).sub (hlog1.const_mul (2 * p.K_M))).add hfrac).const_mul (1 / p.k_w)
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [hcase])).congr_deriv ?_
    rw [hcase]
    field_simp [p.hkw.ne', huKM.ne']
    ring
  · have hdiff_ne : p.d_x - p.k_w * p.K_M ≠ 0 := sub_ne_zero.mpr hcase
    have hlog2 : HasDerivAt (fun t => Real.log (1 + p.k_w * t / p.d_x))
        (p.k_w / (p.d_x + p.k_w * u)) u := by
      have harg_pos : 0 < 1 + p.k_w * u / p.d_x := by
        have : 1 + p.k_w * u / p.d_x = (p.d_x + p.k_w * u) / p.d_x := by field_simp [p.hdx.ne']
        rw [this]
        exact div_pos hudx p.hdx
      have harg : HasDerivAt (fun t => 1 + p.k_w * t / p.d_x) (p.k_w / p.d_x) u := by
        simpa using (((hasDerivAt_id u).const_mul p.k_w).div_const p.d_x).const_add 1
      refine (harg.log harg_pos.ne').congr_deriv ?_
      field_simp [p.hdx.ne', hudx.ne']
    have h1 : HasDerivAt (fun t => t / p.k_w) (1 / p.k_w) u := by
      simpa using (hasDerivAt_id u).div_const p.k_w
    have hsum := (h1.add (hlog1.const_mul (p.K_M ^ 2 / (p.d_x - p.k_w * p.K_M)))).sub
      (hlog2.const_mul (p.d_x ^ 2 / (p.k_w ^ 2 * (p.d_x - p.k_w * p.K_M))))
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [hcase])).congr_deriv ?_
    rw [eq_div_iff (mul_pos huKM hudx).ne']
    field_simp [p.hkw.ne', hdiff_ne, huKM.ne', hudx.ne']
    ring

theorem V_bio_eq_closedForm_of_gt (p : ProtocellParams) {θ : ℝ}
    (hθ_KM : -p.K_M < θ) (hθ_dx : -(p.d_x / p.k_w) < θ) :
    p.V_bio θ = p.V_bio_closedForm θ := by
  let δ : ℝ := min p.K_M (p.d_x / p.k_w)
  have hmem : ∀ u ∈ Set.uIcc (0 : ℝ) θ, 0 < p.K_M + u ∧ 0 < p.d_x + p.k_w * u := by
    intro u hu
    rcases Set.mem_uIcc.mp hu with ⟨h0u, huθ⟩ | ⟨hθu, _⟩
    · exact ⟨by linarith [p.hKM], by nlinarith [p.hdx, p.hkw]⟩
    · refine ⟨by linarith, ?_⟩
      have hu_gt : -(p.d_x / p.k_w) < u := lt_of_lt_of_le hθ_dx hθu
      have hmul : -p.d_x < p.k_w * u := by
        calc
          -p.d_x = p.k_w * (-(p.d_x / p.k_w)) := by field_simp [p.hkw.ne']
          _ < p.k_w * u := mul_lt_mul_of_pos_left hu_gt p.hkw
      linarith
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt
        (fun t => p.η * p.k_w * p.s *
          (if p.d_x = p.k_w * p.K_M then
            (1 / p.k_w) * (t - 2 * p.K_M * Real.log (1 + t / p.K_M) + p.K_M * t / (p.K_M + t))
          else
            t / p.k_w +
              (p.K_M ^ 2 / (p.d_x - p.k_w * p.K_M)) * Real.log (1 + t / p.K_M) -
              (p.d_x ^ 2 / (p.k_w ^ 2 * (p.d_x - p.k_w * p.K_M))) * Real.log (1 + p.k_w * t / p.d_x)))
        (p.η * p.k_w * u * p.xStar u) u := by
    intro u hu
    rcases hmem u hu with ⟨huKM, hudx⟩
    convert (p.workPart_hasDerivAt_of_gt huKM hudx).const_mul (p.η * p.k_w * p.s) using 1
    unfold xStar
    ring
  have hcont : ContinuousOn (fun u => p.η * p.k_w * u * p.xStar u) (Set.uIcc 0 θ) := by
    intro u hu
    rcases hmem u hu with ⟨huKM, hudx⟩
    refine ((continuousAt_const.mul continuousAt_id).mul ?_).continuousWithinAt
    unfold xStar
    exact (continuousAt_const.mul continuousAt_id).div
      ((continuousAt_const.add continuousAt_id).mul
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
      (mul_pos huKM hudx).ne'
  have hint : IntervalIntegrable (fun u => p.η * p.k_w * u * p.xStar u) volume 0 θ :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hzero :
      p.η * p.k_w * p.s *
        (if p.d_x = p.k_w * p.K_M then
          (1 / p.k_w) * (0 - 2 * p.K_M * Real.log (1 + 0 / p.K_M) + p.K_M * 0 / (p.K_M + 0))
        else
          0 / p.k_w +
            (p.K_M ^ 2 / (p.d_x - p.k_w * p.K_M)) * Real.log (1 + 0 / p.K_M) -
            (p.d_x ^ 2 / (p.k_w ^ 2 * (p.d_x - p.k_w * p.K_M))) * Real.log (1 + p.k_w * 0 / p.d_x)) = 0 := by
    by_cases hcase : p.d_x = p.k_w * p.K_M
    · simp [hcase]
    · simp [hcase]
  unfold V_bio V_bio_work_integral V_bio_closedForm
  rw [hftc, hzero, sub_zero]

theorem V_bio_closedForm_hasDerivAt (p : ProtocellParams) {θ : ℝ}
    (hθ_KM : -p.K_M < θ) (hθ_dx : -(p.d_x / p.k_w) < θ) :
    HasDerivAt p.V_bio_closedForm (-(p.η * p.k_w * θ * (p.xStar θ - p.x_req))) θ := by
  have huKM : 0 < p.K_M + θ := by linarith
  have hudx : 0 < p.d_x + p.k_w * θ := by
    have hmul : -p.d_x < p.k_w * θ := by
      calc
        -p.d_x = p.k_w * (-(p.d_x / p.k_w)) := by field_simp [p.hkw.ne']
        _ < p.k_w * θ := mul_lt_mul_of_pos_left hθ_dx p.hkw
    linarith
  have hquad : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * p.γ * t ^ 2) (p.γ * θ) θ := by
    refine ((hasDerivAt_pow 2 θ).const_mul ((1 / 2 : ℝ) * p.γ)).congr_deriv ?_
    ring
  have hwork := (p.workPart_hasDerivAt_of_gt huKM hudx).const_mul (p.η * p.k_w * p.s)
  refine (hquad.sub hwork).congr_deriv ?_
  unfold xStar x_req
  field_simp [p.hη.ne', p.hkw.ne', huKM.ne', hudx.ne']
  ring

theorem V_bio_hasDerivAt (p : ProtocellParams) {θ : ℝ} (hθ : 0 ≤ θ) :
    HasDerivAt p.V_bio (-(p.η * p.k_w * θ * (p.xStar θ - p.x_req))) θ := by
  let lo : ℝ := max (-p.K_M) (-(p.d_x / p.k_w))
  have hlo : lo < 0 := max_lt (neg_lt_zero.mpr p.hKM) (neg_lt_zero.mpr (div_pos p.hdx p.hkw))
  have hθ_lo : lo < θ := lt_of_lt_of_le hlo hθ
  have hclosed := p.V_bio_closedForm_hasDerivAt (lt_of_le_of_lt (le_max_left _ _) hθ_lo)
    (lt_of_le_of_lt (le_max_right _ _) hθ_lo)
  refine hclosed.congr_of_eventuallyEq ?_
  have hev : Set.Ioi lo ∈ 𝓝 θ := Ioi_mem_nhds hθ_lo
  filter_upwards [hev] with t ht
  exact p.V_bio_eq_closedForm_of_gt (lt_of_le_of_lt (le_max_left _ _) ht)
    (lt_of_le_of_lt (le_max_right _ _) ht)

/-- **Corollary 2.6 (Part 2 — Effective Viability Potential Landscape)**:
1. When `μ_v(s) < 1`, `V_bio` is strictly increasing on `[0, ∞)` (unique minimum at death `θ = 0`).
2. When `μ_v(s) > 1`, `V_bio` is a non-convex double-well landscape on `[0, ∞)`:
   strictly rising on `[0, θ_crit]`, strictly falling on `[θ_crit, θ_DKS]`, and strictly rising
   on `[θ_DKS, ∞)`, with strictly positive kinetic barrier depth `ΔV_life(s) = V_bio(θ_crit) - V_bio(θ_DKS) > 0`.
3. Curvature signs at the three equilibria: `V_bio''(0) = γ > 0`, `V_bio''(θ_crit) < 0`, `V_bio''(θ_DKS) > 0`. -/
theorem V_bio_landscape_classification (p : ProtocellParams) :
    -- Subcritical: monotone single-well collapsing to death
    (p.μ_v < 1 → StrictMonoOn p.V_bio (Set.Ici 0) ∧ ∀ θ > 0, p.V_bio 0 < p.V_bio θ) ∧
    -- Supercritical: non-convex double-well with strictly positive barrier depth ΔV_life(s) > 0
    (1 < p.μ_v →
      StrictMonoOn p.V_bio (Set.Icc 0 p.θ_crit) ∧
      StrictAntiOn p.V_bio (Set.Icc p.θ_crit p.θ_DKS) ∧
      StrictMonoOn p.V_bio (Set.Ici p.θ_DKS) ∧
      0 < p.V_bio p.θ_crit - p.V_bio p.θ_DKS ∧
      HasDerivAt (fun t => -(p.η * p.k_w * t * (p.xStar t - p.x_req))) p.γ 0 ∧
      HasDerivAt (fun t => -(p.η * p.k_w * t * (p.xStar t - p.x_req)))
        (-(p.η * p.k_w * p.θ_crit * p.dxStar p.θ_crit)) p.θ_crit ∧
        -(p.η * p.k_w * p.θ_crit * p.dxStar p.θ_crit) < 0 ∧
      HasDerivAt (fun t => -(p.η * p.k_w * t * (p.xStar t - p.x_req)))
        (-(p.η * p.k_w * p.θ_DKS * p.dxStar p.θ_DKS)) p.θ_DKS ∧
        0 < -(p.η * p.k_w * p.θ_DKS * p.dxStar p.θ_DKS)) := by
  refine ⟨?_, ?_⟩
  · intro hsub
    have hmono : StrictMonoOn p.V_bio (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
      · exact fun t ht => (p.V_bio_hasDerivAt ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(p.V_bio_hasDerivAt ht.le).deriv]
        have hlt := (p.subcritical_no_nonneg_roots hsub t ht.le).1
        have hprod : p.η * p.k_w * t * (p.xStar t - p.x_req) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (mul_pos p.hη p.hkw) ht) (sub_neg.mpr hlt)
        linarith
    exact ⟨hmono, fun θ hθ => hmono (le_refl 0) hθ.le hθ⟩
  · intro hsup
    rcases p.supercritical_root_ordering hsup with ⟨hcrit_pos, hcrit_lt_max, hmax_lt_DKS⟩
    have hDKS_pos : 0 < p.θ_DKS := lt_trans p.θ_max_pos hmax_lt_DKS
    have hcrit_lt_DKS : p.θ_crit < p.θ_DKS := lt_trans hcrit_lt_max hmax_lt_DKS
    have hfactor : ∀ t : ℝ, 0 ≤ t → p.quadPoly t = p.γ * p.k_w * (t - p.θ_crit) * (t - p.θ_DKS) := by
      intro t _
      have hsq : (√(p.disc)) ^ 2 = p.disc := Real.sq_sqrt (p.supercritical_disc_pos hsup).le
      have hden : 2 * p.γ * p.k_w ≠ 0 := by positivity [p.hγ, p.hkw]
      unfold quadPoly θ_crit θ_DKS
      have hdisc_def : p.disc =
          (p.γ * (p.d_x + p.k_w * p.K_M) - p.η * p.k_w * p.s) ^ 2 -
            4 * p.γ ^ 2 * p.d_x * p.k_w * p.K_M := rfl
      field_simp [hden, p.hγ.ne', p.hkw.ne']
      nlinarith [hsq, hdisc_def]
    have hmono1 : StrictMonoOn p.V_bio (Set.Icc 0 p.θ_crit) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 p.θ_crit) ?_ ?_
      · exact fun t ht => (p.V_bio_hasDerivAt ht.1).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(p.V_bio_hasDerivAt ht.1.le).deriv]
        have hqp : 0 < p.quadPoly t := by
          rw [hfactor t ht.1.le]
          have h1 : t - p.θ_crit < 0 := sub_neg.mpr ht.2
          have h2 : t - p.θ_DKS < 0 := sub_neg.mpr (lt_trans ht.2 hcrit_lt_DKS)
          exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos p.hγ p.hkw) h1) h2
        have hxlt := (p.xStar_lt_xReq_iff ht.1.le).mpr hqp
        linarith [mul_neg_of_pos_of_neg (mul_pos (mul_pos p.hη p.hkw) ht.1) (sub_neg.mpr hxlt)]
    have hanti2 : StrictAntiOn p.V_bio (Set.Icc p.θ_crit p.θ_DKS) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc p.θ_crit p.θ_DKS) ?_ ?_
      · exact fun t ht => (p.V_bio_hasDerivAt (le_trans hcrit_pos.le ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := lt_trans hcrit_pos ht.1
        rw [(p.V_bio_hasDerivAt ht0.le).deriv]
        have hqp : p.quadPoly t < 0 := by
          rw [hfactor t ht0.le]
          have h1 : 0 < t - p.θ_crit := sub_pos.mpr ht.1
          have h2 : t - p.θ_DKS < 0 := sub_neg.mpr ht.2
          exact mul_neg_of_pos_of_neg (mul_pos (mul_pos p.hγ p.hkw) h1) h2
        have hxgt := (p.xStar_gt_xReq_iff ht0.le).mpr hqp
        linarith [mul_pos (mul_pos (mul_pos p.hη p.hkw) ht0) (sub_pos.mpr hxgt)]
    have hmono3 : StrictMonoOn p.V_bio (Set.Ici p.θ_DKS) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici p.θ_DKS) ?_ ?_
      · exact fun t ht => (p.V_bio_hasDerivAt (le_trans hDKS_pos.le ht)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := lt_trans hDKS_pos ht
        rw [(p.V_bio_hasDerivAt ht0.le).deriv]
        have hqp : 0 < p.quadPoly t := by
          rw [hfactor t ht0.le]
          have h1 : 0 < t - p.θ_crit := sub_pos.mpr (lt_trans hcrit_lt_DKS ht)
          have h2 : 0 < t - p.θ_DKS := sub_pos.mpr ht
          exact mul_pos (mul_pos (mul_pos p.hγ p.hkw) h1) h2
        have hxlt := (p.xStar_lt_xReq_iff ht0.le).mpr hqp
        linarith [mul_neg_of_pos_of_neg (mul_pos (mul_pos p.hη p.hkw) ht0) (sub_neg.mpr hxlt)]
    have hbarrier : 0 < p.V_bio p.θ_crit - p.V_bio p.θ_DKS :=
      sub_pos.mpr (hanti2 ⟨le_refl _, hcrit_lt_DKS.le⟩ ⟨hcrit_lt_DKS.le, le_refl _⟩ hcrit_lt_DKS)
    rcases p.reduced_stability_derivatives hsup with ⟨hg_crit, hg_crit_pos, hg_DKS, hg_DKS_neg⟩
    have hd2_0 : HasDerivAt (fun t => -(p.η * p.k_w * t * (p.xStar t - p.x_req))) p.γ 0 := by
      have hx0 : p.xStar 0 = 0 := by unfold xStar; simp
      have hmul : HasDerivAt (fun t => t * (p.xStar t - p.x_req)) (-p.x_req) 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).fun_mul ((p.xStar_hasDerivAt (le_refl 0)).sub_const p.x_req)
        simpa [hx0] using h1
      convert (hmul.const_mul (-(p.η * p.k_w))) using 1
      · ext t; ring
      · unfold x_req; field_simp [p.hη.ne', p.hkw.ne']
    have hd2_crit : HasDerivAt (fun t => -(p.η * p.k_w * t * (p.xStar t - p.x_req)))
        (-(p.η * p.k_w * p.θ_crit * p.dxStar p.θ_crit)) p.θ_crit := by
      convert hg_crit.const_mul (-(p.η * p.k_w)) using 1
      · ext t; ring
      · ring
    have hd2_DKS : HasDerivAt (fun t => -(p.η * p.k_w * t * (p.xStar t - p.x_req)))
        (-(p.η * p.k_w * p.θ_DKS * p.dxStar p.θ_DKS)) p.θ_DKS := by
      convert hg_DKS.const_mul (-(p.η * p.k_w)) using 1
      · ext t; ring
      · ring
    have hcurv_crit : -(p.η * p.k_w * p.θ_crit * p.dxStar p.θ_crit) < 0 := by
      have : 0 < p.η * p.k_w * (p.θ_crit * p.dxStar p.θ_crit) :=
        mul_pos (mul_pos p.hη p.hkw) hg_crit_pos
      linarith
    have hcurv_DKS : 0 < -(p.η * p.k_w * p.θ_DKS * p.dxStar p.θ_DKS) := by
      have : p.η * p.k_w * (p.θ_DKS * p.dxStar p.θ_DKS) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos p.hη p.hkw) hg_DKS_neg
      linarith
    exact ⟨hmono1, hanti2, hmono3, hbarrier, hd2_0, hd2_crit, hcurv_crit, hd2_DKS, hcurv_DKS⟩

end Corollary26

section RevisionExtensions

/-! ### Critical Fold (`μ_v = 1`): Non-Hyperbolic Semi-Stable Double Root -/

/-- At the bifurcation threshold `μ_v = 1` (`s = s_crit`), the quadratic discriminant
vanishes, the two roots coalesce into the unique non-hyperbolic double root
`θ_crit = θ_DKS = θ_max` (`x*(θ_max) = x_req`), and on `M_0` the slow drift satisfies
`dθ/dt ≤ 0` everywhere (strictly negative for `θ > 0, θ ≠ θ_max`). -/
theorem critical_fold_semi_stable (p : ProtocellParams) (hcrit : p.μ_v = 1) :
    p.s = p.s_crit ∧
    p.disc = 0 ∧
    p.xStar_max = p.x_req ∧
    p.θ_crit = p.θ_max ∧
    p.θ_DKS = p.θ_max ∧
    (∀ θ ≥ 0, p.xStar θ = p.x_req ↔ θ = p.θ_max) ∧
    (∀ θ ≥ 0, p.slowField 0 (p.xStar θ) θ ≤ 0) ∧
    (∀ θ > 0, θ ≠ p.θ_max → p.slowField 0 (p.xStar θ) θ < 0) := by
  have hs : p.s = p.s_crit := by
    unfold μ_v at hcrit
    exact (div_eq_one_iff_eq p.s_crit_pos.ne').mp hcrit
  have hdisc : p.disc = 0 := by
    rw [p.disc_eq_factor, hs, sub_self, mul_zero, zero_mul]
  have hmax : p.xStar_max = p.x_req := by
    have hsub := p.xStar_max_sub_xReq
    rw [hs, sub_self, zero_div] at hsub
    exact sub_eq_zero.mp hsub
  have hsc : p.η * p.k_w * p.s_crit = p.γ * (√p.d_x + √(p.k_w * p.K_M)) ^ 2 := by
    unfold s_crit x_req
    field_simp [p.hη.ne', p.hkw.ne']
  have hsq_dx : (√p.d_x) ^ 2 = p.d_x := Real.sq_sqrt p.hdx.le
  have hsq_kwKM : (√(p.k_w * p.K_M)) ^ 2 = p.k_w * p.K_M :=
    Real.sq_sqrt (mul_nonneg p.hkw.le p.hKM.le)
  have hlin : p.η * p.k_w * p.s - p.γ * (p.d_x + p.k_w * p.K_M) =
      2 * p.γ * √(p.d_x * (p.k_w * p.K_M)) := by
    have hexp : (√p.d_x + √(p.k_w * p.K_M)) ^ 2 =
        p.d_x + p.k_w * p.K_M + 2 * √(p.d_x * (p.k_w * p.K_M)) := by
      calc
        (√p.d_x + √(p.k_w * p.K_M)) ^ 2
            = (√p.d_x) ^ 2 + (√(p.k_w * p.K_M)) ^ 2 + 2 * (√p.d_x * √(p.k_w * p.K_M)) := by ring
        _ = p.d_x + p.k_w * p.K_M + 2 * √(p.d_x * (p.k_w * p.K_M)) := by
          rw [hsq_dx, hsq_kwKM, ← Real.sqrt_mul p.hdx.le]
    rw [hs, hsc, hexp]
    ring
  have hkw_θ : p.k_w * p.θ_max = √(p.d_x * (p.k_w * p.K_M)) := by
    unfold θ_max
    calc
      p.k_w * √(p.d_x * p.K_M / p.k_w)
          = √(p.k_w ^ 2) * √(p.d_x * p.K_M / p.k_w) := by
            rw [Real.sqrt_sq p.hkw.le]
      _ = √(p.k_w ^ 2 * (p.d_x * p.K_M / p.k_w)) := by
            rw [← Real.sqrt_mul (sq_nonneg p.k_w)]
      _ = √(p.d_x * (p.k_w * p.K_M)) := by
            congr 1; field_simp [p.hkw.ne']
  have hθcrit : p.θ_crit = p.θ_max := by
    unfold θ_crit
    rw [hdisc, Real.sqrt_zero, sub_zero, hlin, ← hkw_θ]
    field_simp [p.hγ.ne', p.hkw.ne']
  have hθDKS : p.θ_DKS = p.θ_max := by
    unfold θ_DKS
    rw [hdisc, Real.sqrt_zero, add_zero, hlin, ← hkw_θ]
    field_simp [p.hγ.ne', p.hkw.ne']
  have hiff : ∀ θ ≥ 0, p.xStar θ = p.x_req ↔ θ = p.θ_max := by
    intro θ hθ
    constructor
    · intro hx
      by_contra hne
      have hlt := p.xStar_lt_max_of_ne hθ hne
      linarith [hx, hmax, hlt]
    · intro hteq
      rw [hteq, p.xStar_at_θ_max_eq, hmax]
  have hle0 : ∀ θ ≥ 0, p.slowField 0 (p.xStar θ) θ ≤ 0 := by
    intro θ hθ
    rw [p.slowField_on_M0]
    have hcoeff : 0 ≤ p.ε * p.η * p.k_w * θ := by positivity [p.hε, p.hη, p.hkw, hθ]
    have hxle : p.xStar θ - p.x_req ≤ 0 := by
      linarith [p.xStar_le_max hθ, hmax]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff hxle
  have hlt0 : ∀ θ > 0, θ ≠ p.θ_max → p.slowField 0 (p.xStar θ) θ < 0 := by
    intro θ hθ hne
    rw [p.slowField_on_M0]
    have hcoeff : 0 < p.ε * p.η * p.k_w * θ := by positivity [p.hε, p.hη, p.hkw, hθ]
    have hxlt : p.xStar θ - p.x_req < 0 := by
      linarith [p.xStar_lt_max_of_ne hθ.le hne, hmax]
    exact mul_neg_of_pos_of_neg hcoeff hxlt
  exact ⟨hs, hdisc, hmax, hθcrit, hθDKS, hiff, hle0, hlt0⟩

/-! ### Boundary-Rupture Extension (`d_x(θ) = d_0 + d_B / θ`) -/

/-- Membrane-coupled diffusivity with boundary rupture (`d_0, d_B > 0`):
passive leakage diverges as structural boundary constraint `θ → 0+`. -/
noncomputable def d_x_rupt (d_0 d_B θ : ℝ) : ℝ := d_0 + d_B / θ

/-- Exact quasi-steady internal metabolite branch `x*_rupt(θ)` obtained by
substituting `d_x(θ) = d_0 + d_B / θ` into the fast-timescale equation. -/
noncomputable def xStar_rupt (s K_M k_w d_0 d_B θ : ℝ) : ℝ :=
  s * θ ^ 2 / ((K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B))

/-- Cubic steady-state residual numerator clearing denominators in `x_req - x*_rupt(θ)`. -/
noncomputable def cubicPoly_rupt (s K_M k_w d_0 d_B η γ θ : ℝ) : ℝ :=
  γ * (K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B) - η * k_w * s * θ ^ 2

open Filter Topology

/-- As `θ → 0+`, membrane rupture causes passive diffusive loss `d_x_rupt(θ)` to diverge. -/
theorem d_x_rupt_tendsto_atTop {d_0 d_B : ℝ} (hdB : 0 < d_B) :
    Tendsto (fun θ => d_x_rupt d_0 d_B θ) (𝓝[>] (0 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hM : 0 < max (M - d_0 + 1) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ : 0 < d_B / max (M - d_0 + 1) 1 := div_pos hdB hM
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with θ hball hθpos
  have hθlt : θ < d_B / max (M - d_0 + 1) 1 := by
    have habs : |θ| < d_B / max (M - d_0 + 1) 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hball
    exact (abs_lt.mp habs).2
  have hmul : max (M - d_0 + 1) 1 < d_B / θ := by
    rw [lt_div_iff₀ hθpos]
    calc
      max (M - d_0 + 1) 1 * θ
          < max (M - d_0 + 1) 1 * (d_B / max (M - d_0 + 1) 1) :=
            mul_lt_mul_of_pos_left hθlt hM
      _ = d_B := mul_div_cancel₀ d_B hM.ne'
  have hge : M - d_0 + 1 ≤ max (M - d_0 + 1) 1 := le_max_left _ _
  unfold d_x_rupt
  linarith

/-- Substituting `d_x_rupt d_0 d_B θ` into `s θ / ((K_M + θ)(d_x + k_w θ))`
equals `xStar_rupt s K_M k_w d_0 d_B θ` for all `θ > 0`. -/
theorem xStar_rupt_eq_fast_quot {s K_M k_w d_0 d_B θ : ℝ}
    (hKM : 0 < K_M) (hkw : 0 < k_w) (hd0 : 0 < d_0) (hdB : 0 < d_B) (hθ : 0 < θ) :
    s * θ / ((K_M + θ) * (d_x_rupt d_0 d_B θ + k_w * θ)) =
      xStar_rupt s K_M k_w d_0 d_B θ := by
  have hq : 0 < k_w * θ ^ 2 + d_0 * θ + d_B := by positivity
  have hden1 : K_M + θ ≠ 0 := by linarith
  have hdxq : d_x_rupt d_0 d_B θ + k_w * θ = (k_w * θ ^ 2 + d_0 * θ + d_B) / θ := by
    unfold d_x_rupt
    field_simp [hθ.ne']
    ring
  unfold xStar_rupt
  rw [hdxq]
  field_simp [hθ.ne', hden1, hq.ne']

/-- Properties of `xStar_rupt` for positive parameters:
strict positivity on `(0, ∞)`, vanishings at `0` and `+∞` (`O(θ^2)` and `O(1/θ)`),
global uniform cap `< s / (k_w * K_M)`, exact cubic steady-state equivalence,
global subcritical collapse when `s ≤ x_req * k_w * K_M`, and bistable pair of
positive equilibria whenever `xStar_rupt θ_0 > x_req` at some `θ_0 > 0`. -/
theorem rupturing_boundary_extension {s K_M k_w d_0 d_B η γ : ℝ}
    (hs : 0 < s) (hKM : 0 < K_M) (hkw : 0 < k_w) (hd0 : 0 < d_0) (hdB : 0 < d_B)
    (hη : 0 < η) (hγ : 0 < γ) :
    let x_req := γ / (η * k_w)
    (∀ θ > 0, 0 < xStar_rupt s K_M k_w d_0 d_B θ) ∧
    (∀ θ > 0, xStar_rupt s K_M k_w d_0 d_B θ < s / (k_w * K_M)) ∧
    Tendsto (fun θ => xStar_rupt s K_M k_w d_0 d_B θ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun θ => xStar_rupt s K_M k_w d_0 d_B θ) atTop (𝓝 0) ∧
    (∀ θ ≥ 0, xStar_rupt s K_M k_w d_0 d_B θ - x_req =
      -(cubicPoly_rupt s K_M k_w d_0 d_B η γ θ) /
        (η * k_w * (K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B))) ∧
    (s ≤ x_req * k_w * K_M → ∀ θ > 0, xStar_rupt s K_M k_w d_0 d_B θ < x_req) ∧
    (∀ θ₀ > 0, x_req < xStar_rupt s K_M k_w d_0 d_B θ₀ →
      ∃ θ₁ θ₂, 0 < θ₁ ∧ θ₁ < θ₀ ∧ θ₀ < θ₂ ∧
        xStar_rupt s K_M k_w d_0 d_B θ₁ = x_req ∧
        xStar_rupt s K_M k_w d_0 d_B θ₂ = x_req) := by
  intro x_req
  have hden_pos : ∀ θ ≥ 0, 0 < (K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B) := by
    intro θ hθ
    positivity
  have hpos : ∀ θ > 0, 0 < xStar_rupt s K_M k_w d_0 d_B θ := by
    intro θ hθ
    unfold xStar_rupt
    exact div_pos (mul_pos hs (sq_pos_of_pos hθ)) (hden_pos θ hθ.le)
  have hcap : ∀ θ > 0, xStar_rupt s K_M k_w d_0 d_B θ < s / (k_w * K_M) := by
    intro θ hθ
    unfold xStar_rupt
    have h1 : K_M < K_M + θ := by linarith
    have h2 : k_w * θ ^ 2 < k_w * θ ^ 2 + d_0 * θ + d_B := by
      have hpos2 : 0 < d_0 * θ + d_B := by positivity
      linarith
    have hmul_den : K_M * (k_w * θ ^ 2) < (K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B) :=
      mul_lt_mul h1 h2.le (mul_pos hkw (sq_pos_of_pos hθ)) (by positivity)
    have hden_gt : k_w * K_M * θ ^ 2 < (K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B) := by
      linarith [hmul_den]
    have hdiv : s * θ ^ 2 / ((K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B)) <
        s * θ ^ 2 / (k_w * K_M * θ ^ 2) :=
      div_lt_div_of_pos_left (mul_pos hs (sq_pos_of_pos hθ))
        (by positivity [hkw, hKM, sq_pos_of_pos hθ]) hden_gt
    have hsimp : s * θ ^ 2 / (k_w * K_M * θ ^ 2) = s / (k_w * K_M) := by
      field_simp [hkw.ne', hKM.ne', hθ.ne']
    linarith
  have hcont : ContinuousOn (fun θ => xStar_rupt s K_M k_w d_0 d_B θ) (Set.Ici 0) := by
    unfold xStar_rupt
    refine ContinuousOn.div ((continuous_const.mul (continuous_pow 2)).continuousOn) ?_ ?_
    · exact ((continuous_const.add continuous_id).mul
        (((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).add
          continuous_const)).continuousOn
    · intro θ hθ
      exact (hden_pos θ hθ).ne'
  have h0val : xStar_rupt s K_M k_w d_0 d_B 0 = 0 := by
    unfold xStar_rupt
    simp
  have htend_zero : Tendsto (fun θ => xStar_rupt s K_M k_w d_0 d_B θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc0 : ContinuousWithinAt (fun θ => xStar_rupt s K_M k_w d_0 d_B θ) (Set.Ici 0) 0 :=
      hcont 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    rw [ContinuousWithinAt, h0val] at hc0
    exact hc0.mono_left (nhdsWithin_mono 0 (fun _ hx => hx.le))
  have htend_inf : Tendsto (fun θ => xStar_rupt s K_M k_w d_0 d_B θ) atTop (𝓝 0) := by
    have hbound : ∀ᶠ θ in atTop,
        ‖xStar_rupt s K_M k_w d_0 d_B θ - 0‖ ≤ (s / k_w) * θ⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with θ hθ
      have hxpos : 0 < xStar_rupt s K_M k_w d_0 d_B θ := hpos θ hθ
      have hxle : xStar_rupt s K_M k_w d_0 d_B θ ≤ (s / k_w) * θ⁻¹ := by
        unfold xStar_rupt
        have h1 : θ < K_M + θ := by linarith
        have h2 : k_w * θ ^ 2 ≤ k_w * θ ^ 2 + d_0 * θ + d_B := by
          have hnn2 : 0 ≤ d_0 * θ + d_B := by positivity
          linarith
        have hden : k_w * θ ^ 3 ≤ (K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B) := by
          calc
            k_w * θ ^ 3 = θ * (k_w * θ ^ 2) := by ring
            _ ≤ (K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B) :=
              mul_le_mul h1.le h2 (by positivity) (by positivity)
        have hdiv : s * θ ^ 2 / ((K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B)) ≤
            s * θ ^ 2 / (k_w * θ ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have hsimp : s * θ ^ 2 / (k_w * θ ^ 3) = (s / k_w) * θ⁻¹ := by
          field_simp [hkw.ne', hθ.ne']
        linarith
      rw [sub_zero, Real.norm_of_nonneg hxpos.le]
      exact hxle
    have ht0 : Tendsto (fun θ : ℝ => (s / k_w) * θ⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (s / k_w))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
      (Filter.eventually_gt_atTop 0 |>.mono fun θ hθ => (hpos θ hθ).le)
      (by filter_upwards [hbound, Filter.eventually_gt_atTop 0] with θ hb hθ
          have : 0 ≤ xStar_rupt s K_M k_w d_0 d_B θ := (hpos θ hθ).le
          simpa [sub_zero, Real.norm_of_nonneg this] using hb)
  have hcubic : ∀ θ ≥ 0, xStar_rupt s K_M k_w d_0 d_B θ - x_req =
      -(cubicPoly_rupt s K_M k_w d_0 d_B η γ θ) /
        (η * k_w * (K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B)) := by
    intro θ hθ
    have hd : η * k_w * (K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B) ≠ 0 := by
      positivity [hη, hkw, hKM, hd0, hdB, hθ]
    have hd2 : (K_M + θ) * (k_w * θ ^ 2 + d_0 * θ + d_B) ≠ 0 := (hden_pos θ hθ).ne'
    unfold xStar_rupt cubicPoly_rupt
    dsimp only [x_req]
    field_simp [hd, hd2, hη.ne', hkw.ne']
    ring
  have hsub_all : s ≤ x_req * k_w * K_M →
      ∀ θ > 0, xStar_rupt s K_M k_w d_0 d_B θ < x_req := by
    intro hs_le θ hθ
    have h1 := hcap θ hθ
    have h2 : s / (k_w * K_M) ≤ x_req := (div_le_iff₀ (mul_pos hkw hKM)).mpr (by linarith)
    exact lt_of_lt_of_le h1 h2
  have hbistable : ∀ θ₀ > 0, x_req < xStar_rupt s K_M k_w d_0 d_B θ₀ →
      ∃ θ₁ θ₂, 0 < θ₁ ∧ θ₁ < θ₀ ∧ θ₀ < θ₂ ∧
        xStar_rupt s K_M k_w d_0 d_B θ₁ = x_req ∧
        xStar_rupt s K_M k_w d_0 d_B θ₂ = x_req := by
    intro θ₀ hθ₀ hgt
    have hxreq_pos : 0 < x_req := div_pos hγ (mul_pos hη hkw)
    have hleft_cont : ContinuousOn (fun θ => xStar_rupt s K_M k_w d_0 d_B θ) (Set.Icc 0 θ₀) :=
      hcont.mono (fun _ hx => hx.1)
    have hmem1 : x_req ∈ Set.Icc (xStar_rupt s K_M k_w d_0 d_B 0) (xStar_rupt s K_M k_w d_0 d_B θ₀) := by
      rw [h0val]
      exact ⟨hxreq_pos.le, hgt.le⟩
    obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ := intermediate_value_Icc hθ₀.le hleft_cont hmem1
    dsimp only at hθ₁_eq
    have hθ₁_pos : 0 < θ₁ := by
      rcases eq_or_lt_of_le hθ₁_mem.1 with hzero | hp
      · exfalso
        rw [← hzero, h0val] at hθ₁_eq
        linarith
      · exact hp
    have hθ₁_lt : θ₁ < θ₀ := by
      rcases eq_or_lt_of_le hθ₁_mem.2 with heq | hlt
      · exfalso
        rw [heq] at hθ₁_eq
        linarith
      · exact hlt
    obtain ⟨θ_hi, hθhi_gt, hθhi_lt⟩ : ∃ θ_hi > θ₀, xStar_rupt s K_M k_w d_0 d_B θ_hi < x_req := by
      have hev := (htend_inf.eventually (Iio_mem_nhds hxreq_pos)).and (Filter.eventually_gt_atTop θ₀)
      obtain ⟨θ_hi, h1, h2⟩ := hev.exists
      exact ⟨θ_hi, h2, h1⟩
    have hright_cont : ContinuousOn (fun θ => xStar_rupt s K_M k_w d_0 d_B θ) (Set.Icc θ₀ θ_hi) :=
      hcont.mono (fun _ hx => le_trans hθ₀.le hx.1)
    have hmem2 : x_req ∈ Set.Icc (xStar_rupt s K_M k_w d_0 d_B θ_hi) (xStar_rupt s K_M k_w d_0 d_B θ₀) :=
      ⟨hθhi_lt.le, hgt.le⟩
    obtain ⟨θ₂, hθ₂_mem, hθ₂_eq⟩ := intermediate_value_Icc' hθhi_gt.le hright_cont hmem2
    dsimp only at hθ₂_eq
    have hθ₂_gt : θ₀ < θ₂ := by
      rcases eq_or_lt_of_le hθ₂_mem.1 with heq | hlt
      · exfalso
        rw [← heq] at hθ₂_eq
        linarith
      · exact hlt
    exact ⟨θ₁, θ₂, hθ₁_pos, hθ₁_lt, hθ₂_gt, hθ₁_eq, hθ₂_eq⟩
  exact ⟨hpos, hcap, htend_zero, htend_inf, hcubic, hsub_all, hbistable⟩

end RevisionExtensions

end ProtocellParams

end LoopVerify

end
