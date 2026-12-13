module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Computability.Halting
public import Mathlib.Computability.PartrecCode
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Sections 3 & 4.1: Computational Irreducibility, Semiotic Closure, and Rosen's `(M,R)` Closure

Formalizes:
* Section 3.2 (Proposition 3.1): Finite-horizon decidability (`O(N)` trajectory check) and
  idealized unbounded-horizon undecidability by an explicit reduction from `ComputablePred.halting_problem`
  via a primitive-recursive state-transition operator `Φ` on `Option (Nat.Partrec.Code × ℕ)`.
* Section 3.3 (Eqs. 22–24):
  - Causal-state equivalence relation `∼_ε` is an `Equivalence` (Eq. 22).
  - Statistical complexity `C_μ = -∑ p_i log₂ p_i ≥ 0` for probability distributions.
  - Endogenous semiotic valuation `V_endo(σ_i)`:
    Proves via the Fundamental Theorem of Calculus that under `R_ext ≡ 0` (`Θ̇_j = ε(W_int_j - Γ_j)`),
    Eq. (24) `V_endo(σ_i) = (1/ε) ∑ c_j (E[ΔΘ_j(T_v) | π] - E[ΔΘ_j(T_v) | π_null])` holds
    identically without truncation error, while proving the `O(ε * T_v^2)` remainder bound
    when approximating `V_endo` via gross internal fabrication `∫ ∑ c_j W_int_j` (canceling `Γ_j(Θ₀)`),
    and proving `V_endo(σ_i) = 0` when `W_int ≡ 0` and basal decay depends only on `Θ`.
* Section 4.1 (Eq. 25): Rosen's `(M,R)` relational closure diagram (`e_hat_b`, `β_b = e_hat_b⁻¹`),
  both the closure theorem on a restricted invertible subset and the injectivity obstruction
  on unrestricted function spaces `B → (A → B)`.
-/

noncomputable section

open Filter Set Real MeasureTheory intervalIntegral
open scoped Topology BigOperators

namespace LoopVerify

/-! ## Section 3.2, Proposition 3.1: Finite-Horizon Decidability & Infinite-Horizon Undecidability -/

section Computability

open Nat.Partrec (Code)
open ComputablePred

/-- Explicit discretized state-transition operator embedding universal computation:
state `some (c, k)` simulates code `c` on input `0` for `k` steps; if halting is detected
(`(Code.evaln k c 0).isSome`), a boundary-exit trigger moves the system to `none ∉ Kv_X`. -/
def phiStep : Option (Code × ℕ) → Option (Code × ℕ)
  | none => none
  | some (c, k) => if (Code.evaln k c 0).isSome then none else some (c, k + 1)

/-- Slice of the viability kernel `Kv_X(Θ₀)` avoiding the halting-triggered extinction state `none`. -/
def kvSlice : Set (Option (Code × ℕ)) :=
  {x | x.isSome}

/-- Finite-horizon survival `∀ n ≤ N, Φ^[n] x₀ ∈ Kv_X` is algorithmically decidable
by direct `N`-step simulation (Prop. 3.1(1)). -/
def finiteHorizonViable (x₀ : Option (Code × ℕ)) (N : ℕ) : Bool :=
  (List.range (N + 1)).all (fun n => ((phiStep^[n] x₀)).isSome)

theorem finiteHorizonViable_eq_true_iff (x₀ : Option (Code × ℕ)) (N : ℕ) :
    finiteHorizonViable x₀ N = true ↔ ∀ n ≤ N, (phiStep^[n] x₀) ∈ kvSlice := by
  simp [finiteHorizonViable, kvSlice, List.all_eq_true]

/-- Stronger explicit trajectory lemma for `phiStep^[n] (some (c, 0))`. -/
theorem phiStep_iter_cases (c : Code) (n : ℕ) :
    (∀ k < n, (Code.evaln k c 0).isSome = false) ∧ phiStep^[n] (some (c, 0)) = some (c, n) ∨
    (∃ k < n, (Code.evaln k c 0).isSome = true) ∧ phiStep^[n] (some (c, 0)) = none := by
  induction n with
  | zero =>
    left
    exact ⟨fun _ hk => (Nat.not_lt_zero _ hk).elim, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨hnone, heq⟩ | ⟨⟨k, hk, hsome⟩, heq⟩
    · rw [heq]
      dsimp only [phiStep]
      cases hval : (Code.evaln n c 0).isSome
      · left
        refine ⟨fun k hk => ?_, by simp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · exact hnone k hk'
        · exact hval
      · right
        exact ⟨⟨n, Nat.lt_succ_self n, hval⟩, by simp⟩
    · right
      rw [heq]
      exact ⟨⟨k, Nat.lt_succ_of_lt hk, hsome⟩, rfl⟩

/-- Exact Halting reduction (Prop. 3.1(2)):
`∀ n, Φ^[n] (some (c, 0)) ∈ kvSlice` holds if and only if code `c` does NOT halt on input `0`. -/
theorem asymptotic_viability_iff_not_halts (c : Code) :
    (∀ n : ℕ, phiStep^[n] (some (c, 0)) ∈ kvSlice) ↔ ¬ (Code.eval c 0).Dom := by
  have hmem : ∀ n : ℕ, (phiStep^[n] (some (c, 0)) ∈ kvSlice) ↔
      ∀ k < n, (Code.evaln k c 0).isSome = false := by
    intro n
    rcases phiStep_iter_cases c n with ⟨h1, heq⟩ | ⟨⟨k, hk, hsome⟩, heq⟩
    · simp only [kvSlice, Set.mem_ofPred_eq, heq, Option.isSome_some, true_iff]
      exact h1
    · simp only [kvSlice, Set.mem_ofPred_eq, heq, Option.isSome_none, Bool.false_eq_true, false_iff,
        not_forall, Bool.not_eq_false]
      exact ⟨k, hk, hsome⟩
  have hdom : (Code.eval c 0).Dom ↔ ∃ k : ℕ, (Code.evaln k c 0).isSome = true := by
    rw [Part.dom_iff_mem]
    constructor
    · rintro ⟨x, hx⟩
      rcases Code.evaln_complete.mp hx with ⟨k, hk⟩
      exact ⟨k, Option.isSome_iff_exists.mpr ⟨x, hk⟩⟩
    · rintro ⟨k, hk⟩
      rcases Option.isSome_iff_exists.mp hk with ⟨x, hx⟩
      exact ⟨x, Code.evaln_sound hx⟩
  rw [hdom]
  constructor
  · rintro h ⟨k, hk⟩
    have := (hmem (k + 1)).mp (h (k + 1)) k (Nat.lt_succ_self k)
    rw [hk] at this
    cases this
  · intro hne n
    rw [hmem]
    intro k _
    cases hval : (Code.evaln k c 0).isSome
    · rfl
    · exfalso; exact hne ⟨k, hval⟩

/-- Proposition 3.1(2): The idealized unbounded asymptotic viability problem is undecidable. -/
theorem asymptotic_viability_undecidable :
    ¬ ComputablePred (fun c : Code => ∀ n : ℕ, phiStep^[n] (some (c, 0)) ∈ kvSlice) := by
  intro hcomp
  have hcomp_not : ComputablePred (fun c : Code => ¬ (Code.eval c 0).Dom) :=
    hcomp.of_eq asymptotic_viability_iff_not_halts
  have hhalt : ComputablePred (fun c : Code => (Code.eval c 0).Dom) :=
    (ComputablePred.not hcomp_not).of_eq (fun _ => not_not)
  exact halting_problem 0 hhalt

end Computability

/-! ## Section 3.3: Causal States, Statistical Complexity, and Semiotic Valuation (Eqs. 22–24) -/

/-- Eq. (22): Causal state equivalence `y ← ∼_ε y' ←` iff conditional future distributions coincide. -/
def causalEquiv {Past Future : Type*} (condDist : Past → Future → ℝ) (y y' : Past) : Prop :=
  ∀ fut, condDist y fut = condDist y' fut

theorem causalEquiv_equivalence {Past Future : Type*} (condDist : Past → Future → ℝ) :
    Equivalence (causalEquiv condDist) where
  refl _ _ := rfl
  symm h fut := (h fut).symm
  trans h1 h2 fut := (h1 fut).trans (h2 fut)

/-- Statistical complexity `C_μ = H[S_ε] = -∑ p_i log₂ p_i` (with `0 * log 0 = 0` via `Real.log 0 = 0`). -/
def statisticalComplexity {ι : Type*} (s : Finset ι) (p : ι → ℝ) : ℝ :=
  -∑ i ∈ s, p i * (Real.log (p i) / Real.log 2)

/-- Statistical complexity of any finite probability distribution is nonnegative. -/
theorem statisticalComplexity_nonneg {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nonneg : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    0 ≤ statisticalComplexity s p := by
  unfold statisticalComplexity
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro i hi
  have hpi_le_one : p i ≤ 1 := by
    calc
      p i ≤ ∑ j ∈ s, p j := Finset.single_le_sum hp_nonneg hi
      _ = 1 := hp_sum
  have hpi_nonneg : 0 ≤ p i := hp_nonneg i hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : p i = 0
  · simp [h0]
  · have hpi_pos : 0 < p i := lt_of_le_of_ne hpi_nonneg (Ne.symm h0)
    have hlog_le : Real.log (p i) ≤ 0 := Real.log_nonpos hpi_nonneg hpi_le_one
    exact mul_nonpos_of_nonneg_of_nonpos hpi_nonneg (div_nonpos_of_nonpos_of_nonneg hlog_le hlog2_pos.le)

/-- Trajectory-wise Fundamental Theorem of Calculus reduction underlying Eqs. (23)–(24):
Under `R_ext ≡ 0` (`Θ̇_j = ε (W_int_j - Γ_j)`), the integral in Eq. (23) equals
`(1/ε) ∑ c_j (Θ_j(t₀ + T_v) - Θ_j(t₀))` identically without truncation error. -/
theorem semiotic_trajectory_ftc_exact {m : ℕ} (Icore : Finset (Fin m))
    {ε t₀ Tv : ℝ} (hε : ε ≠ 0) (c : Fin m → ℝ)
    (Θ Wint Γ : Fin m → ℝ → ℝ)
    (hΘ_deriv : ∀ j ∈ Icore, ∀ t ∈ Set.uIcc t₀ (t₀ + Tv),
      HasDerivAt (Θ j) (ε * (Wint j t - Γ j t)) t)
    (hInt : ∀ j ∈ Icore, IntervalIntegrable (fun t => Wint j t - Γ j t) volume t₀ (t₀ + Tv)) :
    (∫ t in t₀..(t₀ + Tv), ∑ j ∈ Icore, c j * (Wint j t - Γ j t)) =
      (1 / ε) * ∑ j ∈ Icore, c j * (Θ j (t₀ + Tv) - Θ j t₀) := by
  have hsum_int : (∫ t in t₀..(t₀ + Tv), ∑ j ∈ Icore, c j * (Wint j t - Γ j t)) =
      ∑ j ∈ Icore, c j * (∫ t in t₀..(t₀ + Tv), Wint j t - Γ j t) := by
    rw [intervalIntegral.integral_finsetSum (fun j hj => (hInt j hj).const_mul (c j))]
    apply Finset.sum_congr rfl
    intro j _
    exact intervalIntegral.integral_const_mul (c j) (fun t => Wint j t - Γ j t)
  rw [hsum_int, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hftc : (∫ t in t₀..(t₀ + Tv), ε * (Wint j t - Γ j t)) =
      Θ j (t₀ + Tv) - Θ j t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hΘ_deriv j hj) ((hInt j hj).const_mul ε)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hint_eq : (∫ t in t₀..(t₀ + Tv), Wint j t - Γ j t) =
      (1 / ε) * (Θ j (t₀ + Tv) - Θ j t₀) := by
    rw [← hftc]
    field_simp [hε]
  rw [hint_eq]
  ring

/-- Expectation-level Eq. (24) identity over a probability/measure space `Ω`:
`V_endo(σ_i)` defined by Eq. (23) equals the RHS of Eq. (24) identically without
truncation error whenever `R_ext ≡ 0`. -/
theorem endo_semiotic_valuation_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (Icore : Finset (Fin m)) {ε t₀ Tv : ℝ} (hε : ε ≠ 0) (c : Fin m → ℝ)
    (Θ_act Θ_null Wint_act Wint_null Γ_act Γ_null : Ω → Fin m → ℝ → ℝ)
    (hΘ_act : ∀ ω, ∀ j ∈ Icore, ∀ t ∈ Set.uIcc t₀ (t₀ + Tv),
      HasDerivAt (Θ_act ω j) (ε * (Wint_act ω j t - Γ_act ω j t)) t)
    (hΘ_null : ∀ ω, ∀ j ∈ Icore, ∀ t ∈ Set.uIcc t₀ (t₀ + Tv),
      HasDerivAt (Θ_null ω j) (ε * (Wint_null ω j t - Γ_null ω j t)) t)
    (hInt_act : ∀ ω, ∀ j ∈ Icore,
      IntervalIntegrable (fun t => Wint_act ω j t - Γ_act ω j t) volume t₀ (t₀ + Tv))
    (hInt_null : ∀ ω, ∀ j ∈ Icore,
      IntervalIntegrable (fun t => Wint_null ω j t - Γ_null ω j t) volume t₀ (t₀ + Tv))
    (hμ_act : ∀ j ∈ Icore, Integrable (fun ω => Θ_act ω j (t₀ + Tv) - Θ_act ω j t₀) μ)
    (hμ_null : ∀ j ∈ Icore, Integrable (fun ω => Θ_null ω j (t₀ + Tv) - Θ_null ω j t₀) μ) :
    let V_endo :=
      (∫ ω, (∫ t in t₀..(t₀ + Tv), ∑ j ∈ Icore, c j * (Wint_act ω j t - Γ_act ω j t)) ∂μ) -
      (∫ ω, (∫ t in t₀..(t₀ + Tv), ∑ j ∈ Icore, c j * (Wint_null ω j t - Γ_null ω j t)) ∂μ)
    V_endo = (1 / ε) * ∑ j ∈ Icore, c j *
      ((∫ ω, (Θ_act ω j (t₀ + Tv) - Θ_act ω j t₀) ∂μ) -
       (∫ ω, (Θ_null ω j (t₀ + Tv) - Θ_null ω j t₀) ∂μ)) := by
  intro V_endo
  have h_eq_act : ∀ ω,
      (∫ t in t₀..(t₀ + Tv), ∑ j ∈ Icore, c j * (Wint_act ω j t - Γ_act ω j t)) =
      (1 / ε) * ∑ j ∈ Icore, c j * (Θ_act ω j (t₀ + Tv) - Θ_act ω j t₀) :=
    fun ω => semiotic_trajectory_ftc_exact Icore hε c (Θ_act ω) (Wint_act ω) (Γ_act ω)
      (hΘ_act ω) (hInt_act ω)
  have h_eq_null : ∀ ω,
      (∫ t in t₀..(t₀ + Tv), ∑ j ∈ Icore, c j * (Wint_null ω j t - Γ_null ω j t)) =
      (1 / ε) * ∑ j ∈ Icore, c j * (Θ_null ω j (t₀ + Tv) - Θ_null ω j t₀) :=
    fun ω => semiotic_trajectory_ftc_exact Icore hε c (Θ_null ω) (Wint_null ω) (Γ_null ω)
      (hΘ_null ω) (hInt_null ω)
  have hsum_int_act : (∫ ω, (1 / ε) * ∑ j ∈ Icore, c j * (Θ_act ω j (t₀ + Tv) - Θ_act ω j t₀) ∂μ) =
      (1 / ε) * ∑ j ∈ Icore, c j * (∫ ω, (Θ_act ω j (t₀ + Tv) - Θ_act ω j t₀) ∂μ) := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun j hj => (hμ_act j hj).const_mul (c j)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact MeasureTheory.integral_const_mul (c j) _
  have hsum_int_null : (∫ ω, (1 / ε) * ∑ j ∈ Icore, c j * (Θ_null ω j (t₀ + Tv) - Θ_null ω j t₀) ∂μ) =
      (1 / ε) * ∑ j ∈ Icore, c j * (∫ ω, (Θ_null ω j (t₀ + Tv) - Θ_null ω j t₀) ∂μ) := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun j hj => (hμ_null j hj).const_mul (c j)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact MeasureTheory.integral_const_mul (c j) _
  dsimp only [V_endo]
  simp_rw [h_eq_act, h_eq_null]
  rw [hsum_int_act, hsum_int_null]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Remainder bound for the `O(ε T_v^2)` decay-cancellation note following Eq. (24):
when canceling the quasi-constant initial decay `Γ_j(Θ₀)` to approximate `V_endo` via
*gross* internal fabrication work `∫ ∑ c_j W_int_j`, the drift error `|∫ ∑ c_j (Γ_act - Γ_null)|`
is bounded by `(L / 2) * ε * T_v^2` whenever each `|diffΓ(t)| ≤ L * ε * (t - t₀)`. -/
theorem gross_work_cancellation_remainder
    {t₀ Tv L ε : ℝ} (hTv : 0 ≤ Tv)
    {diffΓ : ℝ → ℝ}
    (hInt : IntervalIntegrable diffΓ volume t₀ (t₀ + Tv))
    (hbound : ∀ t ∈ Set.Icc t₀ (t₀ + Tv), |diffΓ t| ≤ L * ε * (t - t₀)) :
    |∫ t in t₀..(t₀ + Tv), diffΓ t| ≤ (L / 2) * ε * Tv ^ 2 := by
  have hle : t₀ ≤ t₀ + Tv := by linarith
  have h1 : |∫ t in t₀..(t₀ + Tv), diffΓ t| ≤ ∫ t in t₀..(t₀ + Tv), |diffΓ t| :=
    abs_integral_le_integral_abs hle
  have hbound_int : IntervalIntegrable (fun t => L * ε * (t - t₀)) volume t₀ (t₀ + Tv) :=
    (Continuous.intervalIntegrable (by fun_prop) t₀ (t₀ + Tv))
  have h2 : (∫ t in t₀..(t₀ + Tv), |diffΓ t|) ≤ ∫ t in t₀..(t₀ + Tv), L * ε * (t - t₀) := by
    apply intervalIntegral.integral_mono_on hle hInt.abs hbound_int
    exact hbound
  have h3 : (∫ t in t₀..(t₀ + Tv), L * ε * (t - t₀)) = (L / 2) * ε * Tv ^ 2 := by
    have hftc : (∫ t in t₀..(t₀ + Tv), L * ε * (t - t₀)) =
        (L / 2) * ε * ((t₀ + Tv - t₀) * (t₀ + Tv - t₀)) -
        (L / 2) * ε * ((t₀ - t₀) * (t₀ - t₀)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => (L / 2) * ε * ((u - t₀) * (u - t₀))) ?_ hbound_int
      intro t _
      have hsub : HasDerivAt (fun u : ℝ => u - t₀) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t₀
      have hsq : HasDerivAt (fun u : ℝ => (u - t₀) * (u - t₀)) (1 * (t - t₀) + (t - t₀) * 1) t :=
        hsub.fun_mul hsub
      have hd : HasDerivAt (fun u : ℝ => (L / 2) * ε * ((u - t₀) * (u - t₀)))
          ((L / 2) * ε * (1 * (t - t₀) + (t - t₀) * 1)) t :=
        hsq.const_mul ((L / 2) * ε)
      convert hd using 1
      ring
    rw [hftc]
    ring
  linarith

/-- For any automated device with `W_int ≡ 0` and policy-independent basal decay `Γ`,
`V_endo(σ_i) = 0` identically. -/
theorem automated_semiotic_valuation_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (Icore : Finset (Fin m)) (t₀ Tv : ℝ) (c : Fin m → ℝ)
    (Γ : Ω → Fin m → ℝ → ℝ) :
    (∫ ω, (∫ t in t₀..(t₀ + Tv), ∑ j ∈ Icore, c j * (0 - Γ ω j t)) ∂μ) -
    (∫ ω, (∫ t in t₀..(t₀ + Tv), ∑ j ∈ Icore, c j * (0 - Γ ω j t)) ∂μ) = 0 :=
  sub_self _

/-! ## Section 4.1, Eq. (25): Rosen's `(M,R)` Closure to Efficient Causation -/

/-- Evaluation map `e_hat b Φ := Φ b` from Eq. (25). -/
def rosenEval {A B : Type*} (b : B) (Φ : B → (A → B)) : A → B :=
  Φ b

/-- If `e_hat b` has an inverse `β_b` on a subset `S ⊆ Hom(B, Hom(A, B))`, then choosing `Φ := β_b f`
closes the impredicative loop `Φ b = f` (Eq. 25). -/
theorem rosen_closure_of_right_inverse {A B : Type*} (b : B)
    (β : (A → B) → (B → (A → B)))
    (hright : ∀ f, rosenEval b (β f) = f) (f : A → B) :
    let Φ := β f
    Φ b = f :=
  hright f

/-- Mathematical necessity of restricting to a "relevant subset":
On the unrestricted full space `B → (A → B)`, `rosenEval b` is NEVER injective whenever
`A` is nonempty and `B` has at least two distinct elements. -/
theorem rosenEval_not_injective_unrestricted {A B : Type*}
    (hA : Nonempty A) (b₁ b₂ : B) (hb : b₁ ≠ b₂) (b : B) :
    ¬ Function.Injective (rosenEval (A := A) (B := B) b) := by
  classical
  intro hinj
  rcases hA with ⟨a⟩
  let Φ₁ : B → (A → B) := fun _ _ => b₁
  let Φ₂ : B → (A → B) := fun x _ => if x = b then b₁ else b₂
  have heq : rosenEval b Φ₁ = rosenEval b Φ₂ := by
    funext _
    simp [rosenEval, Φ₁, Φ₂]
  have hΦ : Φ₁ = Φ₂ := hinj heq
  by_cases h1 : b₁ = b
  · have h2 : b₂ ≠ b := fun h => hb (h1.trans h.symm)
    have hev : Φ₁ b₂ a = Φ₂ b₂ a := congr_fun (congr_fun hΦ b₂) a
    dsimp only [Φ₁, Φ₂] at hev
    rw [ite_eq_right_iff.mpr (fun h => absurd h h2)] at hev
    exact hb hev
  · have hev : Φ₁ b₁ a = Φ₂ b₁ a := congr_fun (congr_fun hΦ b₁) a
    dsimp only [Φ₁, Φ₂] at hev
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1)] at hev
    exact hb hev

end LoopVerify

end
