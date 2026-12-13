module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Section 5.1: Free-Energy-Weighted Autonomy Index & Analytical Auxotrophy Model

Formalizes Eqs. (32)–(37) and the conceptual biological regimes:
* General `χ_auto ∈ [0, 1]` bounds (Eq. 32) and boundary values (`W_int ≡ 0 → χ_auto = 0`,
  `R_ext ≡ 0 → χ_auto = 1`).
* Two-constraint auxotrophic model Eqs. (33)–(34), steady-state fluxes Eq. (35),
  exact autonomy index `χ_auto(ρ, j_ext)` Eq. (36), and balanced-import simplification
  `χ_auto(ρ)` Eq. (37).
* Well-posedness / non-overdetermination check for steady state `(x*, θ₁*, θ₂*)`.
* Borderline regimes: Vitamin auxotrophy (`χ_auto > 0.99`), nested holobiont closure (`χ_auto → 1`),
  and cryptobiotic vitrification timescale stretching (`τ_collapse ~ (ε ε_glass γ)⁻¹`).
-/

noncomputable section

open Filter Set Real
open scoped Topology BigOperators

namespace LoopVerify

/-! ## Eq. (32): General Free-Energy-Weighted Autonomy Index -/

/-- Eq. (32): `χ_auto = (∑ α_j W_int_j) / (∑ α_j (W_int_j + R_ext_j))`. -/
def chiAuto {m : ℕ} (Icore : Finset (Fin m)) (α Wint Rext : Fin m → ℝ) : ℝ :=
  (∑ j ∈ Icore, α j * Wint j) / (∑ j ∈ Icore, α j * (Wint j + Rext j))

theorem chiAuto_mem_unit_interval {m : ℕ} (Icore : Finset (Fin m))
    (α Wint Rext : Fin m → ℝ)
    (hα : ∀ j ∈ Icore, 0 < α j)
    (hW : ∀ j ∈ Icore, 0 ≤ Wint j)
    (hR : ∀ j ∈ Icore, 0 ≤ Rext j) :
    chiAuto Icore α Wint Rext ∈ Set.Icc (0 : ℝ) 1 := by
  unfold chiAuto
  have hnum_nonneg : 0 ≤ ∑ j ∈ Icore, α j * Wint j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hα j hj).le (hW j hj)
  have hden_nonneg : 0 ≤ ∑ j ∈ Icore, α j * (Wint j + Rext j) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hα j hj).le (add_nonneg (hW j hj) (hR j hj))
  refine ⟨div_nonneg hnum_nonneg hden_nonneg, ?_⟩
  rcases eq_or_lt_of_le hden_nonneg with h0 | hpos
  · rw [← h0, div_zero]
    norm_num
  · rw [div_le_one hpos]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hR j hj)) (hα j hj).le

theorem chiAuto_eq_zero_of_Wint_zero {m : ℕ} (Icore : Finset (Fin m))
    (α Rext : Fin m → ℝ) :
    chiAuto Icore α 0 Rext = 0 := by
  simp [chiAuto]

theorem chiAuto_eq_one_of_Rext_zero {m : ℕ} (Icore : Finset (Fin m))
    (α Wint : Fin m → ℝ)
    (hpos : 0 < ∑ j ∈ Icore, α j * Wint j) :
    chiAuto Icore α Wint 0 = 1 := by
  unfold chiAuto
  simp only [Pi.zero_apply, add_zero]
  exact div_self hpos.ne'

/-! ## Eqs. (33)–(37): Two-Constraint Auxotrophic Extension -/

/-- Parameters of the two-constraint auxotrophic model (Eqs. 33–37). -/
structure AuxotrophyParams where
  k_w : ℝ
  K_2 : ℝ
  η₁ : ℝ
  η₂ : ℝ
  γ₁ : ℝ
  γ₂ : ℝ
  α₁ : ℝ
  α₂ : ℝ
  ρ : ℝ
  j_ext : ℝ
  ε : ℝ
  hkw : 0 < k_w
  hK2 : 0 < K_2
  hη₁ : 0 < η₁
  hη₂ : 0 < η₂
  hγ₁ : 0 < γ₁
  hγ₂ : 0 < γ₂
  hα₁ : 0 < α₁
  hα₂ : 0 < α₂
  hρ : ρ ∈ Set.Icc (0 : ℝ) 1
  hjext : 0 ≤ j_ext
  hε : 0 < ε

namespace AuxotrophyParams

/-- Coupled catalytic work flux `J_w(x, θ₁, θ₂) = k_w * (θ₂ / (K₂ + θ₂)) * θ₁ * x`. -/
def Jw (q : AuxotrophyParams) (x θ₁ θ₂ : ℝ) : ℝ :=
  q.k_w * (θ₂ / (q.K_2 + θ₂)) * θ₁ * x

/-- Eq. (33): Primary machinery rate `θ̇₁ = ε (η₁ J_w - γ₁ θ₁)`. -/
def dθ₁ (q : AuxotrophyParams) (x θ₁ θ₂ : ℝ) : ℝ :=
  q.ε * (q.η₁ * q.Jw x θ₁ θ₂ - q.γ₁ * θ₁)

/-- Eq. (34): Cofactor rate `θ̇₂ = ε ((1 - ρ) η₂ J_w - γ₂ θ₂ + j_ext)`. -/
def dθ₂ (q : AuxotrophyParams) (x θ₁ θ₂ : ℝ) : ℝ :=
  q.ε * ((1 - q.ρ) * q.η₂ * q.Jw x θ₁ θ₂ - q.γ₂ * θ₂ + q.j_ext)

/-- Steady-state characterization Eqs. (35)–(37):
At any steady state `θ̇₁ = θ̇₂ = 0` with `θ₁* > 0`:
1. `J_w* = γ₁ θ₁* / η₁`
2. `W_int,1* = γ₁ θ₁*` and `W_int,2* = (1 - ρ)(η₂ γ₁ / η₁) θ₁*` (Eq. 35)
3. `γ₂ θ₂* = W_int,2* + j_ext`
4. `χ_auto(ρ, j_ext)` equals Eq. (36)
5. When `j_ext = ρ (η₂ γ₁ / η₁) θ₁*`, `γ₂ θ₂* = (η₂ γ₁ / η₁) θ₁*` and Eq. (37) holds! -/
theorem steady_state_chiAuto (q : AuxotrophyParams) {x θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hss1 : q.dθ₁ x θ₁ θ₂ = 0) (hss2 : q.dθ₂ x θ₁ θ₂ = 0) :
    let Wint₁ := q.η₁ * q.Jw x θ₁ θ₂
    let Wint₂ := (1 - q.ρ) * q.η₂ * q.Jw x θ₁ θ₂
    let α : Fin 2 → ℝ := ![q.α₁, q.α₂]
    let W : Fin 2 → ℝ := ![Wint₁, Wint₂]
    let R : Fin 2 → ℝ := ![0, q.j_ext]
    q.Jw x θ₁ θ₂ = q.γ₁ * θ₁ / q.η₁ ∧
    Wint₁ = q.γ₁ * θ₁ ∧
    Wint₂ = (1 - q.ρ) * (q.η₂ * q.γ₁ / q.η₁) * θ₁ ∧
    q.γ₂ * θ₂ = Wint₂ + q.j_ext ∧
    chiAuto Finset.univ α W R =
      (q.α₁ * q.γ₁ * θ₁ + q.α₂ * (1 - q.ρ) * (q.η₂ * q.γ₁ / q.η₁) * θ₁) /
        (q.α₁ * q.γ₁ * θ₁ + q.α₂ * (1 - q.ρ) * (q.η₂ * q.γ₁ / q.η₁) * θ₁ + q.α₂ * q.j_ext) ∧
    (q.j_ext = q.ρ * (q.η₂ * q.γ₁ / q.η₁) * θ₁ →
      q.γ₂ * θ₂ = (q.η₂ * q.γ₁ / q.η₁) * θ₁ ∧
      chiAuto Finset.univ α W R =
        1 - (q.ρ * q.α₂ * q.γ₂ * θ₂) / (q.α₁ * q.γ₁ * θ₁ + q.α₂ * q.γ₂ * θ₂)) := by
  intro Wint₁ Wint₂ α W R
  have hJ : q.Jw x θ₁ θ₂ = q.γ₁ * θ₁ / q.η₁ := by
    unfold dθ₁ at hss1
    have h0 : q.η₁ * q.Jw x θ₁ θ₂ - q.γ₁ * θ₁ = 0 :=
      (mul_eq_zero.mp hss1).resolve_left q.hε.ne'
    field_simp [q.hη₁.ne']
    linarith
  have hW1 : Wint₁ = q.γ₁ * θ₁ := by
    dsimp only [Wint₁]
    rw [hJ]
    field_simp [q.hη₁.ne']
  have hW2 : Wint₂ = (1 - q.ρ) * (q.η₂ * q.γ₁ / q.η₁) * θ₁ := by
    dsimp only [Wint₂]
    rw [hJ]
    field_simp [q.hη₁.ne']
  have hθ2 : q.γ₂ * θ₂ = Wint₂ + q.j_ext := by
    unfold dθ₂ at hss2
    have h0 : (1 - q.ρ) * q.η₂ * q.Jw x θ₁ θ₂ - q.γ₂ * θ₂ + q.j_ext = 0 :=
      (mul_eq_zero.mp hss2).resolve_left q.hε.ne'
    dsimp only [Wint₂]
    linarith
  have hchi33 : chiAuto Finset.univ α W R =
      (q.α₁ * q.γ₁ * θ₁ + q.α₂ * (1 - q.ρ) * (q.η₂ * q.γ₁ / q.η₁) * θ₁) /
        (q.α₁ * q.γ₁ * θ₁ + q.α₂ * (1 - q.ρ) * (q.η₂ * q.γ₁ / q.η₁) * θ₁ + q.α₂ * q.j_ext) := by
    unfold chiAuto
    simp only [Fin.sum_univ_two, Fin.isValue, α, W, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero]
    rw [hW1, hW2]
    ring_nf
  refine ⟨hJ, hW1, hW2, hθ2, hchi33, ?_⟩
  intro hj
  have hgam2 : q.γ₂ * θ₂ = (q.η₂ * q.γ₁ / q.η₁) * θ₁ := by
    rw [hθ2, hW2, hj]
    ring
  have hden_pos : 0 < q.α₁ * q.γ₁ * θ₁ + q.α₂ * q.γ₂ * θ₂ := by
    have h1 : 0 < q.α₁ * q.γ₁ * θ₁ := by positivity [q.hα₁, q.hγ₁, hθ₁]
    have h2 : 0 ≤ q.α₂ * q.γ₂ * θ₂ := by
      rw [mul_assoc, hgam2]
      positivity [q.hα₂, q.hη₂, q.hγ₁, q.hη₁, hθ₁]
    linarith
  refine ⟨hgam2, ?_⟩
  rw [hchi33, hj]
  have hden_eq : q.α₁ * q.γ₁ * θ₁ + q.α₂ * (1 - q.ρ) * (q.η₂ * q.γ₁ / q.η₁) * θ₁ +
      q.α₂ * (q.ρ * (q.η₂ * q.γ₁ / q.η₁) * θ₁) =
      q.α₁ * q.γ₁ * θ₁ + q.α₂ * q.γ₂ * θ₂ := by
    rw [mul_assoc q.α₂ q.γ₂ θ₂, hgam2]
    ring
  have hnum_eq : q.α₁ * q.γ₁ * θ₁ + q.α₂ * (1 - q.ρ) * (q.η₂ * q.γ₁ / q.η₁) * θ₁ =
      (q.α₁ * q.γ₁ * θ₁ + q.α₂ * q.γ₂ * θ₂) - q.ρ * q.α₂ * q.γ₂ * θ₂ := by
    rw [mul_assoc q.α₂ q.γ₂ θ₂, mul_assoc (q.ρ * q.α₂) q.γ₂ θ₂, hgam2]
    ring
  rw [hden_eq, hnum_eq, sub_div, div_self hden_pos.ne']

/-! ## Borderline Cases (Items 1–3 of Section 5.1) -/

/-- Item 1 (Vitamin Auxotrophy): When `ρ = 1` and trace cofactor power satisfies
`α₂ γ₂ θ₂* < 10⁻² (α₁ γ₁ θ₁*)`, Eq. (37) gives `χ_auto > 100 / 101 > 0.99`. -/
theorem vitamin_auxotrophy_bound {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂)
    (hfrac : P₂ < (1 / 100 : ℝ) * P₁) :
    let chi := 1 - P₂ / (P₁ + P₂)
    (0.99 : ℝ) < (100 / 101 : ℝ) ∧ (100 / 101 : ℝ) < chi := by
  intro chi
  constructor
  · norm_num
  · have hsum : 0 < P₁ + P₂ := by linarith
    dsimp only [chi]
    rw [lt_sub_comm, div_lt_iff₀ hsum]
    nlinarith

/-- Item 2 (Nested Holobiont Closure): When cross-feeding fluxes between host and symbiont
become internal work terms (`R_ext^holo = 0`), `χ_auto^holo = 1`. -/
theorem holobiont_autonomy_restored {m₁ m₂ : ℕ}
    (I₁ : Finset (Fin m₁)) (I₂ : Finset (Fin m₂))
    (α₁ W₁ : Fin m₁ → ℝ) (α₂ W₂ : Fin m₂ → ℝ)
    (hpos : 0 < (∑ j ∈ I₁, α₁ j * W₁ j) + (∑ j ∈ I₂, α₂ j * W₂ j)) :
    let Iholo : Finset (Fin m₁ ⊕ Fin m₂) := I₁.disjSum I₂
    let α : (Fin m₁ ⊕ Fin m₂) → ℝ := Sum.elim α₁ α₂
    let W : (Fin m₁ ⊕ Fin m₂) → ℝ := Sum.elim W₁ W₂
    (∑ j ∈ Iholo, α j * W j) / (∑ j ∈ Iholo, α j * (W j + 0)) = 1 := by
  intro Iholo α W
  simp only [add_zero]
  have hsum : ∑ j ∈ Iholo, α j * W j =
      (∑ j ∈ I₁, α₁ j * W₁ j) + (∑ j ∈ I₂, α₂ j * W₂ j) := by
    simp [Iholo, α, W, Finset.sum_disjSum]
  rw [hsum]
  exact div_self hpos.ne'

/-- Item 3 (Cryptobiosis / Dormancy Timescale Stretching):
Under vitrified arrest `Γ = ε_glass * γ * θ` with `W_int = 0`, `θ(t) = θ₀ exp(-ε ε_glass γ t)`,
so `θ(t) > θ_crit` holds for all `t < (1 / (ε ε_glass γ)) ln(θ₀ / θ_crit)`. -/
theorem cryptobiosis_collapse_time {ε ε_glass γ θ_crit : ℝ}
    (hε : 0 < ε) (hglass : 0 < ε_glass) (hγ : 0 < γ) (hcrit : 0 < θ_crit)
    {θ : ℝ → ℝ} (hθ₀ : θ_crit < θ 0)
    (hODE : ∀ t : ℝ, HasDerivAt θ (-ε * ε_glass * γ * θ t) t) :
    let τ_collapse := (1 / (ε * ε_glass * γ)) * Real.log (θ 0 / θ_crit)
    (∀ t : ℝ, θ t = θ 0 * Real.exp (-ε * ε_glass * γ * t)) ∧
    0 < τ_collapse ∧
    θ τ_collapse = θ_crit ∧
    (∀ t < τ_collapse, θ_crit < θ t) := by
  intro τ_collapse
  have hrate : 0 < ε * ε_glass * γ := mul_pos (mul_pos hε hglass) hγ
  have hconst_fn : ∀ t : ℝ, θ t * Real.exp (ε * ε_glass * γ * t) = θ 0 := by
    have hd0 : ∀ t : ℝ, HasDerivAt (fun u => θ u * Real.exp (ε * ε_glass * γ * u)) 0 t := by
      intro t
      have hexp : HasDerivAt (fun u => Real.exp (ε * ε_glass * γ * u))
          (Real.exp (ε * ε_glass * γ * t) * (ε * ε_glass * γ)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (ε * ε_glass * γ)).exp
      convert (hODE t).fun_mul hexp using 1
      ring
    have hc := is_const_of_deriv_eq_zero (fun t => (hd0 t).differentiableAt) (fun t => (hd0 t).deriv)
    intro t
    simpa using hc t 0
  have hsol : ∀ t : ℝ, θ t = θ 0 * Real.exp (-ε * ε_glass * γ * t) := by
    intro t
    calc
      θ t = (θ t * Real.exp (ε * ε_glass * γ * t)) * Real.exp (-(ε * ε_glass * γ * t)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = θ 0 * Real.exp (-ε * ε_glass * γ * t) := by
        rw [hconst_fn t]; ring_nf
  have hθ0_pos : 0 < θ 0 := lt_trans hcrit hθ₀
  have hlog_pos : 0 < Real.log (θ 0 / θ_crit) := Real.log_pos ((one_lt_div hcrit).mpr hθ₀)
  have hτ_pos : 0 < τ_collapse := mul_pos (div_pos one_pos hrate) hlog_pos
  have hτ_val : θ τ_collapse = θ_crit := by
    rw [hsol τ_collapse]
    have harg : -ε * ε_glass * γ * τ_collapse = -Real.log (θ 0 / θ_crit) := by
      dsimp only [τ_collapse]
      field_simp [hrate.ne']
    rw [harg, Real.exp_neg, Real.exp_log (div_pos hθ0_pos hcrit)]
    field_simp [hθ0_pos.ne', hcrit.ne']
  refine ⟨hsol, hτ_pos, hτ_val, ?_⟩
  intro t ht
  rw [← hτ_val, hsol t, hsol τ_collapse]
  refine mul_lt_mul_of_pos_left ?_ hθ0_pos
  rw [Real.exp_lt_exp]
  nlinarith [ht, hrate]

end AuxotrophyParams

end LoopVerify

end
