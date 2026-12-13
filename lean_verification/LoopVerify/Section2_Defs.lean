module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-!
# Sections 2.1–2.3 & Case 1: Coupled Slow-Fast Dynamics, Closure, and Viability Kernels

Formalizes:
* Section 2.2: Chemotaxis integral feedback (`ṁ = k_R [CheR] - k_B [CheBp] A`) and derived
  endogenous setpoint `r_der(Θ) = (k_R * Θ_CheR) / (k_B * Θ_CheB)`.
* Section 2.3: Coupled slow-fast framework (Eq. 2), Assumption 2.1 (kinetic constraint turnover),
  Definition 2.2 (`I_core`, `D_death`, boundary `B`), Eqs. (4)–(5) complement identity
  `K_v = (X × Θ) \ B_extinct`, Eq. (6) Nagumo tangential condition via `tangentConeAt`,
  and boundary absorption for `D_death`.
* Section 2.4 (Case 1): Automated device (`η = 0`) persistence under `R_ext = γ θ₀` and
  exponential collapse under `R_ext = 0`.
-/

noncomputable section

open Filter Set Real
open scoped Topology

namespace LoopVerify

/-! ## Section 2.2: Bacterial Chemotaxis Integral Feedback -/

/-- Methylation rate in bacterial chemotaxis (`ṁ = k_R [CheR] - k_B [CheB_p] A`). -/
def chemotaxisMethylationRate (kR cheR kB cheBp A : ℝ) : ℝ :=
  kR * cheR - kB * cheBp * A

/-- Derived endogenous receptor activity setpoint `r_der(Θ) = (k_R Θ_CheR) / (k_B Θ_CheB)`. -/
def chemotaxisDerivedSetpoint (kR cheR kB cheBp : ℝ) : ℝ :=
  (kR * cheR) / (kB * cheBp)

/-- Steady state `ṁ = 0` holds if and only if `A = r_der(Θ)`. -/
theorem chemotaxis_steady_state_iff {kR cheR kB cheBp A : ℝ}
    (hkB : 0 < kB) (hcheBp : 0 < cheBp) :
    chemotaxisMethylationRate kR cheR kB cheBp A = 0 ↔
      A = chemotaxisDerivedSetpoint kR cheR kB cheBp := by
  have hden : kB * cheBp ≠ 0 := mul_ne_zero hkB.ne' hcheBp.ne'
  unfold chemotaxisMethylationRate chemotaxisDerivedSetpoint
  constructor
  · intro h
    field_simp [hden]
    linarith
  · intro h
    rw [h]
    field_simp [hden]
    ring

/-- The derived setpoint is strictly increasing in the enzyme ratio `Θ_CheR / Θ_CheB`. -/
theorem chemotaxis_setpoint_strictMono_ratio {kR kB r₁ r₂ : ℝ}
    (hkR : 0 < kR) (hkB : 0 < kB) (hr : r₁ < r₂) :
    (kR / kB) * r₁ < (kR / kB) * r₂ := by
  have hpos : 0 < kR / kB := div_pos hkR hkB
  exact mul_lt_mul_of_pos_left hr hpos

/-! ## Section 2.3: General Slow-Fast Dynamics, Assumption 2.1, and Eqs. (4)–(6) -/

/-- Abstract coupled slow-fast dynamical structure (Eq. 2). -/
structure SlowFastConstraintDynamics (n m : ℕ) where
  ε : ℝ
  hε : 0 < ε
  Wint : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)
  Γ : (Fin m → ℝ) → (Fin m → ℝ)
  Icore : Finset (Fin m)
  hIcore : Icore.Nonempty

/-- Death/extinction boundary `D_death := {Θ ∈ ℝ_{≥0}^m | ∃ k ∈ I_core, Θ_k = 0}` (Def. 2.2(2)). -/
def Ddeath {n m : ℕ} (S : SlowFastConstraintDynamics n m) : Set (Fin m → ℝ) :=
  {Θ | (∀ j, 0 ≤ Θ j) ∧ ∃ k ∈ S.Icore, Θ k = 0}

/-- Minimal core catalytic condition (Def. 2.2(2)(i)): `Wint_j(x, Θ) = 0` on `D_death`. -/
def CatalyticCoreZeroOnDeath {n m : ℕ} (S : SlowFastConstraintDynamics n m) : Prop :=
  ∀ x Θ, Θ ∈ Ddeath S → ∀ j ∈ S.Icore, S.Wint x Θ j = 0

/-- Assumption 2.1 as literally stated: positive basal decay when `Θ_j > 0`, and `Γ_j(0) = 0`. -/
def Assumption21Literal {n m : ℕ} (S : SlowFastConstraintDynamics n m) : Prop :=
  (∀ Θ, (∀ i, 0 ≤ Θ i) → ∀ j, 0 < Θ j →
    ∃ γmin > 0, γmin * Θ j ≤ S.Γ Θ j ∧ 0 < S.Γ Θ j) ∧
  (∀ j, S.Γ 0 j = 0)

/-- Componentwise boundary vanishing needed so `D_death` does not push `Θ_k` negative
when `Θ_k = 0` while other components `Θ_i > 0`. -/
def DecayVanishesAtZeroComponent {n m : ℕ} (S : SlowFastConstraintDynamics n m) : Prop :=
  ∀ Θ, (∀ i, 0 ≤ Θ i) → ∀ k, Θ k = 0 → S.Γ Θ k = 0

/-- Mathematical check on `D_death` invariance:
If `Γ_k(Θ) > 0` at a point `Θ ∈ D_death` where `Θ_k = 0` (which is NOT ruled out by `Γ(0) = 0`
alone), then under `R_ext = 0` the derivative `Θ̇_k = ε(0 - Γ_k(Θ))` is strictly negative,
so any differentiable trajectory starting there immediately becomes negative (`Θ_k(t) < 0`
for small `t > 0`), leaving `ℝ_{≥0}^m`. -/
theorem death_boundary_negative_excursion_if_decay_nonzero {n m : ℕ}
    (S : SlowFastConstraintDynamics n m)
    (hW : CatalyticCoreZeroOnDeath S)
    {x : ℝ → Fin n → ℝ} {Θ : ℝ → Fin m → ℝ} {k : Fin m}
    (hk : k ∈ S.Icore)
    (hD : Θ 0 ∈ Ddeath S) (hk0 : Θ 0 k = 0)
    (hΓpos : 0 < S.Γ (Θ 0) k)
    (hODE : HasDerivAt (fun t => Θ t k) (S.ε * (S.Wint (x 0) (Θ 0) k - S.Γ (Θ 0) k)) 0) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, Θ t k < 0 := by
  have hW0 : S.Wint (x 0) (Θ 0) k = 0 := hW (x 0) (Θ 0) hD k hk
  have hderiv_neg : S.ε * (S.Wint (x 0) (Θ 0) k - S.Γ (Θ 0) k) < 0 := by
    rw [hW0, zero_sub]
    exact mul_neg_of_pos_of_neg S.hε (neg_lt_zero.mpr hΓpos)
  have htend : Tendsto (slope (fun t => Θ t k) 0) (𝓝[≠] 0)
      (𝓝 (S.ε * (S.Wint (x 0) (Θ 0) k - S.Γ (Θ 0) k))) :=
    hODE.tendsto_slope
  have hev : {t : ℝ | slope (fun s => Θ s k) 0 t < 0} ∈ 𝓝[≠] (0 : ℝ) :=
    htend.eventually (gt_mem_nhds hderiv_neg)
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have ht_ne : t ≠ 0 := ne_of_gt ht.1
  have ht_mem : t ∈ Metric.ball (0 : ℝ) δ ∩ ({0} : Set ℝ)ᶜ :=
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht_ne⟩
  have hq : slope (fun s => Θ s k) 0 t < 0 := hball ht_mem
  rw [slope_def_field, sub_zero, hk0, sub_zero] at hq
  have ht_pos : 0 < t := ht.1
  exact (div_neg_iff.mp hq).elim (fun ⟨_, h⟩ => (ht_pos.not_gt h).elim) (fun ⟨h, _⟩ => h)

/-- Conversely, when `Γ_k(Θ) = 0` at `Θ_k = 0` (`DecayVanishesAtZeroComponent`) and `Θ̇_k`
satisfies a linear Lipschitz bound `‖Θ̇_k‖ ≤ K * ‖Θ_k‖`, Grönwall's uniqueness theorem proves
that `Θ_k(0) = 0` forces `Θ_k(t) = 0` for all `t ∈ [0, T]` (`D_death` is truly absorbing). -/
theorem death_boundary_absorbing_of_component_vanishing {n m : ℕ}
    (_S : SlowFastConstraintDynamics n m)
    {θk θk' : ℝ → ℝ} {K T : ℝ} (_hT : 0 ≤ T)
    (hcont : ContinuousOn θk (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt θk (θk' t) (Set.Ici t) t)
    (h0 : θk 0 = 0)
    (hlip : ∀ t ∈ Set.Ico 0 T, ‖θk' t‖ ≤ K * ‖θk t‖) :
    ∀ t ∈ Set.Icc 0 T, θk t = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hcont hderiv h0 hlip

/-! ### Eqs. (4)–(5): Complement Identity Between `B_extinct` and `K_v` -/

section ViabilityComplement

variable {State Policy Dist : Type*}

/-- Core minimum along a trajectory mapped to `ENNReal` (`[0, ∞]`), avoiding the unbounded-above
degeneracy of real-valued `sSup`-based `liminf` on `ℝ`. -/
def minCoreENNReal (Icore : Finset (Fin m)) (Θ : ℝ → Fin m → ℝ) (t : ℝ) : ENNReal :=
  ENNReal.ofReal (if h : Icore.Nonempty then Icore.inf' h (fun j => Θ t j) else 0)

/-- Eq. (4): Basin of structural extinction `B_extinct` (using `ENNReal`-valued `liminf`). -/
def BExtinct (Icore : Finset (Fin m))
    (traj : State → Policy → Dist → ℝ → Fin m → ℝ)
    (admissibleDist : Set Dist) : Set State :=
  {s₀ | ∀ π : Policy, ∃ d ∈ admissibleDist,
    Filter.liminf (minCoreENNReal Icore (traj s₀ π d)) atTop = 0}

/-- Eq. (5): Endogenous viability kernel `K_v` as positive asymptotic lower limit. -/
def KViable (Icore : Finset (Fin m))
    (traj : State → Policy → Dist → ℝ → Fin m → ℝ)
    (admissibleDist : Set Dist) : Set State :=
  {s₀ | ∃ π : Policy, ∀ d ∈ admissibleDist,
    0 < Filter.liminf (minCoreENNReal Icore (traj s₀ π d)) atTop}

/-- Exact set-theoretic complement identity between Eq. (4) and Eq. (5). -/
theorem kViable_eq_compl_bExtinct (Icore : Finset (Fin m))
    (traj : State → Policy → Dist → ℝ → Fin m → ℝ)
    (admissibleDist : Set Dist) :
    KViable Icore traj admissibleDist = (BExtinct Icore traj admissibleDist)ᶜ := by
  ext s₀
  simp only [KViable, BExtinct, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists,
    not_and, pos_iff_ne_zero]

end ViabilityComplement

/-! ### Eq. (6): Nagumo Tangential Condition via Bouligand Contingent Cone -/

/-- Nagumo's tangential viability condition (Eq. 6) using Mathlib's `tangentConeAt`. -/
def NagumoCondition {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Kv : Set X) (F : X → D → Set X) (Dset : Set D) : Prop :=
  ∀ z ∈ frontier Kv, ∀ d ∈ Dset, (F z d ∩ tangentConeAt ℝ Kv z).Nonempty

/-! ## Section 2.4 (Case 1): Automated Device (`η = 0`) -/

/-- When `η = 0` and external repair ceases (`R_ext = 0`), the slow constraint obeys
`θ̇ = -ε * γ * θ`, giving `θ(t) = θ₀ * exp(-ε * γ * t) → 0` for every initial `θ₀`. -/
theorem automated_device_exponential_collapse
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    {θ : ℝ → ℝ}
    (hODE : ∀ t : ℝ, HasDerivAt θ (-ε * γ * θ t) t) :
    (∀ t : ℝ, θ t = θ 0 * Real.exp (-ε * γ * t)) ∧
      Tendsto θ atTop (𝓝 0) := by
  have hconst : ∀ t : ℝ, θ t * Real.exp (ε * γ * t) = θ 0 := by
    have hderiv0 : ∀ t : ℝ, HasDerivAt (fun s => θ s * Real.exp (ε * γ * s)) 0 t := by
      intro t
      have hexp : HasDerivAt (fun s => Real.exp (ε * γ * s)) (Real.exp (ε * γ * t) * (ε * γ)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (ε * γ)).exp
      convert (hODE t).mul hexp using 1
      ring
    have hconst_fn := is_const_of_deriv_eq_zero
      (fun t => (hderiv0 t).differentiableAt)
      (fun t => (hderiv0 t).deriv)
    intro t
    have := hconst_fn t 0
    simpa using this
  have hsol : ∀ t : ℝ, θ t = θ 0 * Real.exp (-ε * γ * t) := by
    intro t
    have h := hconst t
    have hpos : Real.exp (ε * γ * t) ≠ 0 := Real.exp_ne_zero _
    calc
      θ t = (θ t * Real.exp (ε * γ * t)) * Real.exp (-(ε * γ * t)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = θ 0 * Real.exp (-ε * γ * t) := by
        rw [h]
        ring_nf
  refine ⟨hsol, ?_⟩
  have hneg : -(ε * γ) < 0 := neg_lt_zero.mpr (mul_pos hε hγ)
  have htend_exp : Tendsto (fun t : ℝ => Real.exp (-(ε * γ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  have htend_mul : Tendsto (fun t : ℝ => θ 0 * Real.exp (-ε * γ * t)) atTop (𝓝 (θ 0 * 0)) := by
    have hfn : (fun t : ℝ => θ 0 * Real.exp (-ε * γ * t)) =
        (fun t : ℝ => θ 0 * Real.exp (-(ε * γ) * t)) := by
      ext t; ring_nf
    rw [hfn]
    exact tendsto_const_nhds.mul htend_exp
  simp only [mul_zero] at htend_mul
  refine htend_mul.congr (fun t => (hsol t).symm)

/-- Under constant external maintenance `R_ext = γ * θ₀` (`η = 0`), the automated device
relaxes to `θ → θ₀` and `x_eq = (s * θ₀) / ((K_M + θ₀) * (d_x + k_w * θ₀))`. -/
theorem automated_device_maintained_steady_state
    {s K_M d_x k_w θ₀ : ℝ}
    (hKM : 0 < K_M) (hdx : 0 < d_x) (hkw : 0 < k_w) (hθ₀ : 0 < θ₀) :
    let x_eq := s * θ₀ / ((K_M + θ₀) * (d_x + k_w * θ₀))
    s * θ₀ / (K_M + θ₀) - d_x * x_eq - k_w * θ₀ * x_eq = 0 := by
  intro x_eq
  have h1 : K_M + θ₀ ≠ 0 := by linarith
  have h2 : d_x + k_w * θ₀ ≠ 0 := by positivity
  dsimp only [x_eq]
  field_simp [h1, h2]
  ring

end LoopVerify

end
