module

public import LoopVerify.Section2_Prop25
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

/-!
# Section 4.2 & Proposition 4.1: Ultrastable Viability Rescue

Formalizes Eqs. (27)–(31) and verifies Proposition 4.1 (note that the stress-sensitivity
curvature parameter written `α` here corresponds to `κ` in the manuscript):
* Configuration-dependent efficiency `η(z) = η₀ / (1 + α z^2)` (Eq. 27),
  derived setpoint `x_req(z) = x_req,0 (1 + α z^2)`, and critical threshold
  `s_crit(z) = s_min (1 + α z^2)` (Eq. 28).
* Prop. 4.1(1): `I_viable(s_crisis) = (-z_viab, +z_viab)` characterization (Eq. 31) and
  automatic containment `I_viable ⊂ [-1, 1]` under Eq. (29) (`s_min < s_crisis < s_crit(z₀)`).
* Prop. 4.1(2): Exact slow-manifold equivalence `x*(θ) ≥ x_req(z) ↔ |z| ≤ z_viab ∧ θ ∈ [θ_crit, θ_DKS]`,
  strict interior equivalence, downward-relaxation locking when `θ(τ_hit) > θ_DKS`,
  and failure of a naive constant optimal gate `x_req,0`.
* Prop. 4.1(3): ODE lower bound `θ(t) ≥ θ₀ exp(-ε γ t)`, safe grace time `T_safe(ε)`,
  strict uniform diffusivity margin `δ_margin = x_req(z_target) - x*(θ_floor) > 0` across
  `{|z| ≥ z_target, θ ≥ θ_floor}`, and the Markov-inequality asymptotic rescue limit
  `P(Rescue) → 1` as `σ_explore^2 / ε → ∞`.
-/

noncomputable section

open Filter Set Real MeasureTheory
open scoped Topology ENNReal

namespace LoopVerify

/-- Parameters of the ultrastable configuration-gated protocell model (Eqs. 27–30; `α` denotes `κ`). -/
structure UltrastableParams where
  K_M : ℝ
  d_x : ℝ
  k_w : ℝ
  η₀ : ℝ
  γ : ℝ
  α : ℝ
  ε : ℝ
  z₀ : ℝ
  s_high : ℝ
  s_crisis : ℝ
  hKM : 0 < K_M
  hdx : 0 < d_x
  hkw : 0 < k_w
  hη₀ : 0 < η₀
  hγ : 0 < γ
  hα : 0 < α
  hε : 0 < ε
  hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1
  hshigh : 0 < s_high
  hscrisis : 0 < s_crisis

namespace UltrastableParams

/-- Eq. (27): Configuration-dependent catalytic synthesis efficiency `η(z) = η₀ / (1 + α z^2)`. -/
def etaZ (u : UltrastableParams) (z : ℝ) : ℝ :=
  u.η₀ / (1 + u.α * z ^ 2)

lemma etaZ_pos (u : UltrastableParams) (z : ℝ) : 0 < u.etaZ z := by
  unfold etaZ
  have hden : 0 < 1 + u.α * z ^ 2 := by positivity [u.hα, sq_nonneg z]
  exact div_pos u.hη₀ hden

/-- Underlying `ProtocellParams` at given substrate level `s > 0` and configuration `z`. -/
def toProtocell (u : UltrastableParams) (s : ℝ) (hs : 0 < s) (z : ℝ) : ProtocellParams where
  K_M := u.K_M
  d_x := u.d_x
  k_w := u.k_w
  η := u.etaZ z
  γ := u.γ
  s := s
  ε := u.ε
  hKM := u.hKM
  hdx := u.hdx
  hkw := u.hkw
  hη := u.etaZ_pos z
  hγ := u.hγ
  hs := hs
  hε := u.hε

/-- Baseline required precursor `x_req,0 = γ / (η₀ k_w)` at `z = 0`. -/
def x_req0 (u : UltrastableParams) : ℝ :=
  u.γ / (u.η₀ * u.k_w)

/-- Optimal critical substrate threshold `s_min = x_req,0 (√d_x + √(k_w K_M))^2` at `z = 0`. -/
def s_min (u : UltrastableParams) : ℝ :=
  u.x_req0 * (√u.d_x + √(u.k_w * u.K_M)) ^ 2

/-- Eq. (28): Configuration-dependent required precursor `x_req(z) = x_req,0 (1 + α z^2)`. -/
def x_reqZ (u : UltrastableParams) (z : ℝ) : ℝ :=
  u.x_req0 * (1 + u.α * z ^ 2)

/-- Eq. (28): Configuration-dependent critical threshold `s_crit(z) = s_min (1 + α z^2)`. -/
def s_critZ (u : UltrastableParams) (z : ℝ) : ℝ :=
  u.s_min * (1 + u.α * z ^ 2)

/-- Viable half-width `z_viab = √((s_crisis - s_min) / (α * s_min))` from Eq. (31). -/
def z_viab (u : UltrastableParams) : ℝ :=
  √((u.s_crisis - u.s_min) / (u.α * u.s_min))

/-- Optimal peak constraint `θ_max = √(d_x K_M / k_w)` (independent of `s` and `z`). -/
def θ_max (u : UltrastableParams) : ℝ :=
  √(u.d_x * u.K_M / u.k_w)

lemma x_req0_pos (u : UltrastableParams) : 0 < u.x_req0 := by
  unfold x_req0; positivity [u.hγ, u.hη₀, u.hkw]

lemma s_min_pos (u : UltrastableParams) : 0 < u.s_min := by
  unfold s_min
  have hsum : 0 < √u.d_x + √(u.k_w * u.K_M) := by
    positivity [Real.sqrt_pos.mpr u.hdx, Real.sqrt_pos.mpr (mul_pos u.hkw u.hKM)]
  positivity [u.x_req0_pos, hsum]

lemma θ_max_pos (u : UltrastableParams) : 0 < u.θ_max := by
  unfold θ_max
  exact Real.sqrt_pos.mpr (div_pos (mul_pos u.hdx u.hKM) u.hkw)

/-- Eq. (28) verification: `x_req(toProtocell s z) = x_reqZ z` and `s_crit(toProtocell s z) = s_critZ z`. -/
theorem toProtocell_x_req_and_s_crit (u : UltrastableParams) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    (u.toProtocell s hs z).x_req = u.x_reqZ z ∧
    (u.toProtocell s hs z).s_crit = u.s_critZ z ∧
    (u.toProtocell s hs z).θ_max = u.θ_max := by
  have hden : 1 + u.α * z ^ 2 ≠ 0 := by positivity [u.hα, sq_nonneg z]
  have h1 : (u.toProtocell s hs z).x_req = u.x_reqZ z := by
    unfold ProtocellParams.x_req toProtocell etaZ x_reqZ x_req0
    dsimp only
    field_simp [u.hη₀.ne', u.hkw.ne', hden]
  refine ⟨h1, ?_, rfl⟩
  dsimp only [ProtocellParams.s_crit, s_critZ, s_min]
  rw [h1]
  unfold x_reqZ
  dsimp only [toProtocell]
  ring

/-- **Proposition 4.1(1)**: Viable configuration window `I_viable = (-z_viab, +z_viab)`.
Also proves `0 < z_viab < |z₀| ≤ 1` automatically from Eq. (29) (`s_min < s_crisis < s_crit(z₀)`). -/
theorem viable_window_iff (u : UltrastableParams)
    (hcrisis : u.s_min < u.s_crisis ∧ u.s_crisis < u.s_critZ u.z₀) :
    (0 < u.z_viab ∧ u.z_viab < |u.z₀| ∧ |u.z₀| ≤ 1) ∧
    (∀ z : ℝ, z ∈ Set.Ioo (-u.z_viab) u.z_viab ↔ u.s_critZ z < u.s_crisis) ∧
    (∀ z : ℝ, z ∈ Set.Icc (-u.z_viab) u.z_viab ↔ u.s_critZ z ≤ u.s_crisis) := by
  have hsmin : 0 < u.s_min := u.s_min_pos
  have hαs : 0 < u.α * u.s_min := mul_pos u.hα hsmin
  have hzviab_pos : 0 < u.z_viab := by
    unfold z_viab
    exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hcrisis.1) hαs)
  have hzviab_sq : u.z_viab ^ 2 = (u.s_crisis - u.s_min) / (u.α * u.s_min) := by
    unfold z_viab
    exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hcrisis.1.le) hαs.le)
  have hz0_abs : |u.z₀| ≤ 1 := abs_le.mpr u.hz₀
  have hzviab_lt_z0 : u.z_viab < |u.z₀| := by
    have hsq_lt : u.z_viab ^ 2 < u.z₀ ^ 2 := by
      rw [hzviab_sq]
      have h2 := hcrisis.2
      unfold s_critZ at h2
      have hlt : u.s_crisis - u.s_min < u.s_min * u.α * u.z₀ ^ 2 := by linarith
      rw [div_lt_iff₀ hαs]
      linarith
    have hsq_abs : u.z_viab ^ 2 < |u.z₀| ^ 2 := by simpa [sq_abs] using hsq_lt
    nlinarith [hzviab_pos, abs_nonneg u.z₀]
  refine ⟨⟨hzviab_pos, hzviab_lt_z0, hz0_abs⟩, ?_, ?_⟩
  · intro z
    rw [Set.mem_Ioo, ← abs_lt]
    constructor
    · intro h
      have hsq : z ^ 2 < u.z_viab ^ 2 := by
        simpa [sq_abs] using sq_lt_sq' (abs_lt.mp h).1 (abs_lt.mp h).2
      rw [hzviab_sq, lt_div_iff₀ hαs] at hsq
      unfold s_critZ
      linarith
    · intro h
      unfold s_critZ at h
      have hsq : z ^ 2 < u.z_viab ^ 2 := by
        rw [hzviab_sq, lt_div_iff₀ hαs]
        linarith
      rw [← sq_abs] at hsq
      nlinarith [hzviab_pos, abs_nonneg z]
  · intro z
    rw [Set.mem_Icc, ← abs_le]
    constructor
    · intro h
      have hsq : z ^ 2 ≤ u.z_viab ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
      rw [hzviab_sq, le_div_iff₀ hαs] at hsq
      unfold s_critZ
      linarith
    · intro h
      unfold s_critZ at h
      have hsq : z ^ 2 ≤ u.z_viab ^ 2 := by
        rw [hzviab_sq, le_div_iff₀ hαs]
        linarith
      rw [← sq_abs] at hsq
      nlinarith [hzviab_pos, abs_nonneg z]

/-- **Proposition 4.1(2)**: Exact characterization of `x*(θ) ≥ x_req(z)` and `x*(θ) > x_req(z)`,
including the closed-vs-open endpoint at `z = ±z_viab` and downward relaxation when `θ > θ_DKS`. -/
theorem viability_capture_and_locking (u : UltrastableParams)
    (hcrisis : u.s_min < u.s_crisis ∧ u.s_crisis < u.s_critZ u.z₀)
    {z θ : ℝ} (hθ : 0 ≤ θ) :
    let pz := u.toProtocell u.s_crisis u.hscrisis z
    -- 1. Non-strict inequality holds on the CLOSED interval `[-z_viab, +z_viab]`
    (pz.xStar θ ≥ pz.x_req ↔ z ∈ Set.Icc (-u.z_viab) u.z_viab ∧
      θ ∈ Set.Icc pz.θ_crit pz.θ_DKS) ∧
    -- 2. Strict inequality (positive growth `θ̇ > 0`) holds on the OPEN interval `I_viable = (-z_viab, +z_viab)`
    (pz.xStar θ > pz.x_req ↔ z ∈ Set.Ioo (-u.z_viab) u.z_viab ∧
      θ ∈ Set.Ioo pz.θ_crit pz.θ_DKS) ∧
    -- 3. At the endpoints `z = ±z_viab` and `θ = θ_max`, `x*(θ_max) = x_req(±z_viab)` holds even though `±z_viab ∉ I_viable`
    ((u.toProtocell u.s_crisis u.hscrisis u.z_viab).xStar u.θ_max =
      (u.toProtocell u.s_crisis u.hscrisis u.z_viab).x_req) ∧
    -- 4. Locking caveat: if `z ∈ I_viable` and `θ > θ_DKS`, then `θ > θ_crit` yet `x*(θ) < x_req(z)` (`θ̇ < 0`, gate > 0!)
    (z ∈ Set.Ioo (-u.z_viab) u.z_viab → pz.θ_DKS < θ →
      pz.θ_crit < θ ∧ pz.xStar θ < pz.x_req ∧ 0 < max 0 (pz.x_req - pz.xStar θ)) := by
  intro pz
  rcases u.viable_window_iff hcrisis with ⟨⟨hzv_pos, _, _⟩, hIoo, hIcc⟩
  have hconv := u.toProtocell_x_req_and_s_crit u.hscrisis z
  have hconv_end := u.toProtocell_x_req_and_s_crit u.hscrisis u.z_viab
  -- Helper: quadPoly factorization when `0 ≤ pz.disc`
  have hquad_factor : ∀ (q : ProtocellParams), 0 ≤ q.disc →
      ∀ t : ℝ, q.quadPoly t = q.γ * q.k_w * (t - q.θ_crit) * (t - q.θ_DKS) := by
    intro q hdisc t
    have hsq : (√(q.disc)) ^ 2 = q.disc := Real.sq_sqrt hdisc
    have hden : 2 * q.γ * q.k_w ≠ 0 := by positivity [q.hγ, q.hkw]
    unfold ProtocellParams.quadPoly ProtocellParams.θ_crit ProtocellParams.θ_DKS
    have hdisc_def : q.disc =
        (q.γ * (q.d_x + q.k_w * q.K_M) - q.η * q.k_w * q.s) ^ 2 -
          4 * q.γ ^ 2 * q.d_x * q.k_w * q.K_M := rfl
    field_simp [hden, q.hγ.ne', q.hkw.ne']
    nlinarith [hsq, hdisc_def]
  have hdisc_nonneg_of_Icc : z ∈ Set.Icc (-u.z_viab) u.z_viab → 0 ≤ pz.disc := by
    intro hz
    have hs_le : pz.s_crit ≤ pz.s := by
      rw [hconv.2.1]
      exact (hIcc z).mp hz
    have h1 : pz.η * pz.k_w * (pz.s_crit - pz.s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos pz.hη pz.hkw).le (sub_nonpos.mpr hs_le)
    have h2 : pz.γ * (√pz.d_x - √(pz.k_w * pz.K_M)) ^ 2 - pz.η * pz.k_w * pz.s ≤ 0 := by
      have hsc : pz.η * pz.k_w * pz.s_crit = pz.γ * (√pz.d_x + √(pz.k_w * pz.K_M)) ^ 2 := by
        unfold ProtocellParams.s_crit ProtocellParams.x_req
        field_simp [pz.hη.ne', pz.hkw.ne']
      have hsq_le : (√pz.d_x - √(pz.k_w * pz.K_M)) ^ 2 ≤ (√pz.d_x + √(pz.k_w * pz.K_M)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg pz.d_x, Real.sqrt_nonneg (pz.k_w * pz.K_M)]
      have hlt : pz.η * pz.k_w * pz.s_crit ≤ pz.η * pz.k_w * pz.s :=
        mul_le_mul_of_nonneg_left hs_le (mul_pos pz.hη pz.hkw).le
      nlinarith [pz.hγ]
    rw [pz.disc_eq_factor]
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have h1 : pz.xStar θ ≥ pz.x_req ↔ z ∈ Set.Icc (-u.z_viab) u.z_viab ∧
      θ ∈ Set.Icc pz.θ_crit pz.θ_DKS := by
    constructor
    · intro hge
      have hmax_ge : pz.x_req ≤ pz.xStar_max := le_trans hge (pz.xStar_le_max hθ)
      have hs_ge : pz.s_crit ≤ pz.s := by
        have hsub : 0 ≤ pz.xStar_max - pz.x_req := sub_nonneg.mpr hmax_ge
        rw [pz.xStar_max_sub_xReq] at hsub
        have hsum_pos : 0 < (√pz.d_x + √(pz.k_w * pz.K_M)) ^ 2 := by
          positivity [Real.sqrt_pos.mpr pz.hdx, Real.sqrt_pos.mpr (mul_pos pz.hkw pz.hKM)]
        have := (div_nonneg_iff.mp hsub).elim (fun ⟨h, _⟩ => h) (fun ⟨_, h⟩ => (hsum_pos.not_ge h).elim)
        linarith
      have hz : z ∈ Set.Icc (-u.z_viab) u.z_viab := (hIcc z).mpr (by rwa [← hconv.2.1])
      have hdisc : 0 ≤ pz.disc := hdisc_nonneg_of_Icc hz
      have hq_nonpos : pz.quadPoly θ ≤ 0 := by
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact ((pz.xStar_eq_xReq_iff hθ).mp heq.symm).le
        · exact ((pz.xStar_gt_xReq_iff hθ).mp hlt).le
      rw [hquad_factor pz hdisc θ] at hq_nonpos
      have hcrit_le_DKS : pz.θ_crit ≤ pz.θ_DKS := by
        unfold ProtocellParams.θ_crit ProtocellParams.θ_DKS
        have hden : 0 < 2 * pz.γ * pz.k_w := by positivity [pz.hγ, pz.hkw]
        exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg pz.disc]) hden.le
      have hgk : 0 < pz.γ * pz.k_w := mul_pos pz.hγ pz.hkw
      have hprod_le : (θ - pz.θ_crit) * (θ - pz.θ_DKS) ≤ 0 := by
        nlinarith
      have hmem : θ ∈ Set.Icc pz.θ_crit pz.θ_DKS := by
        rcases mul_nonpos_iff.mp hprod_le with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact ⟨by linarith, by linarith⟩
        · have : pz.θ_DKS ≤ pz.θ_crit := by linarith
          have heq : pz.θ_crit = pz.θ_DKS := le_antisymm hcrit_le_DKS this
          exact ⟨by linarith, by linarith⟩
      exact ⟨hz, hmem⟩
    · rintro ⟨hz, hmem⟩
      have hdisc : 0 ≤ pz.disc := hdisc_nonneg_of_Icc hz
      have hprod_le : (θ - pz.θ_crit) * (θ - pz.θ_DKS) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmem.1) (sub_nonpos.mpr hmem.2)
      have hq_nonpos : pz.quadPoly θ ≤ 0 := by
        rw [hquad_factor pz hdisc θ, mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_pos pz.hγ pz.hkw).le hprod_le
      rcases eq_or_lt_of_le hq_nonpos with heq | hlt
      · exact ((pz.xStar_eq_xReq_iff hθ).mpr heq).ge
      · exact ((pz.xStar_gt_xReq_iff hθ).mpr hlt).le
  have h2 : pz.xStar θ > pz.x_req ↔ z ∈ Set.Ioo (-u.z_viab) u.z_viab ∧
      θ ∈ Set.Ioo pz.θ_crit pz.θ_DKS := by
    constructor
    · intro hgt
      have hmax_gt : pz.x_req < pz.xStar_max := lt_of_lt_of_le hgt (pz.xStar_le_max hθ)
      have hs_gt : pz.s_crit < pz.s := by
        have hsub : 0 < pz.xStar_max - pz.x_req := sub_pos.mpr hmax_gt
        rw [pz.xStar_max_sub_xReq] at hsub
        have hsum_pos : 0 < (√pz.d_x + √(pz.k_w * pz.K_M)) ^ 2 := by
          positivity [Real.sqrt_pos.mpr pz.hdx, Real.sqrt_pos.mpr (mul_pos pz.hkw pz.hKM)]
        have := (div_pos_iff.mp hsub).elim (fun ⟨h, _⟩ => h) (fun ⟨_, h⟩ => (hsum_pos.not_gt h).elim)
        linarith
      have hz : z ∈ Set.Ioo (-u.z_viab) u.z_viab := (hIoo z).mpr (by rwa [← hconv.2.1])
      have hsup : 1 < pz.μ_v := pz.μ_v_gt_one_iff.mpr hs_gt
      have hdisc : 0 < pz.disc := pz.supercritical_disc_pos hsup
      have hq_neg : pz.quadPoly θ < 0 := (pz.xStar_gt_xReq_iff hθ).mp hgt
      rw [hquad_factor pz hdisc.le θ] at hq_neg
      have hcrit_lt_DKS : pz.θ_crit < pz.θ_DKS := by
        rcases pz.supercritical_root_ordering hsup with ⟨_, hcm, hmD⟩
        exact lt_trans hcm hmD
      have hgk : 0 < pz.γ * pz.k_w := mul_pos pz.hγ pz.hkw
      have hprod_neg : (θ - pz.θ_crit) * (θ - pz.θ_DKS) < 0 := by nlinarith
      rcases mul_neg_iff.mp hprod_neg with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact ⟨hz, ⟨by linarith, by linarith⟩⟩
      · linarith
    · rintro ⟨hz, hmem⟩
      have hs_gt : pz.s_crit < pz.s := by
        rw [hconv.2.1]
        exact (hIoo z).mp hz
      have hsup : 1 < pz.μ_v := pz.μ_v_gt_one_iff.mpr hs_gt
      have hdisc : 0 < pz.disc := pz.supercritical_disc_pos hsup
      have hprod_neg : (θ - pz.θ_crit) * (θ - pz.θ_DKS) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hmem.1) (sub_neg.mpr hmem.2)
      have hq_neg : pz.quadPoly θ < 0 := by
        rw [hquad_factor pz hdisc.le θ, mul_assoc]
        exact mul_neg_of_pos_of_neg (mul_pos pz.hγ pz.hkw) hprod_neg
      exact (pz.xStar_gt_xReq_iff hθ).mpr hq_neg
  have h3 : (u.toProtocell u.s_crisis u.hscrisis u.z_viab).xStar u.θ_max =
      (u.toProtocell u.s_crisis u.hscrisis u.z_viab).x_req := by
    let p_end := u.toProtocell u.s_crisis u.hscrisis u.z_viab
    have hsc_end : p_end.s_crit = u.s_crisis := by
      rw [hconv_end.2.1]
      unfold s_critZ z_viab
      have hsq : (√((u.s_crisis - u.s_min) / (u.α * u.s_min))) ^ 2 =
          (u.s_crisis - u.s_min) / (u.α * u.s_min) :=
        Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hcrisis.1.le) (mul_pos u.hα u.s_min_pos).le)
      rw [hsq]
      field_simp [u.hα.ne', u.s_min_pos.ne']
      ring
    rw [← hconv_end.2.2, p_end.xStar_at_θ_max_eq]
    have hsub : p_end.xStar_max - p_end.x_req = 0 := by
      rw [p_end.xStar_max_sub_xReq, hsc_end]
      change (u.s_crisis - u.s_crisis) / _ = 0
      simp
    linarith
  refine ⟨h1, h2, h3, ?_⟩
  intro hz hgtDKS
  have hs_gt : pz.s_crit < pz.s := by
    rw [hconv.2.1]; exact (hIoo z).mp hz
  have hsup : 1 < pz.μ_v := pz.μ_v_gt_one_iff.mpr hs_gt
  rcases pz.supercritical_root_ordering hsup with ⟨_, hcm, hmD⟩
  have hcrit_lt : pz.θ_crit < θ := lt_trans (lt_trans hcm hmD) hgtDKS
  have hlt_x : pz.xStar θ < pz.x_req := by
    by_contra! hge
    have := (h1.mp hge).2.2
    linarith
  exact ⟨hcrit_lt, hlt_x, lt_max_of_lt_right (sub_pos.mpr hlt_x)⟩

/-- Failure of a naive constant gate `max(0, x_req,0 - x)`:
Whenever `x_req,0 < x < x_req(z)`, the naive gate vanishes while `θ̇ < 0`. -/
theorem naive_constant_gate_premature_shutoff (u : UltrastableParams)
    {s z x θ : ℝ} (hs : 0 < s) (hθ : 0 < θ)
    (hx_lo : u.x_req0 < x) (hx_hi : x < u.x_reqZ z) :
    max 0 (u.x_req0 - x) = 0 ∧ (u.toProtocell s hs z).slowField 0 x θ < 0 := by
  refine ⟨max_eq_left (sub_nonpos.mpr hx_lo.le), ?_⟩
  have hconv := (u.toProtocell_x_req_and_s_crit hs z).1
  unfold ProtocellParams.slowField toProtocell
  dsimp only
  have hxr : u.etaZ z * u.k_w * θ * x - u.γ * θ + 0 =
      u.etaZ z * u.k_w * θ * (x - (u.toProtocell s hs z).x_req) := by
    unfold ProtocellParams.x_req toProtocell
    dsimp only
    field_simp [(u.etaZ_pos z).ne', u.hkw.ne']
    ring
  rw [hxr, hconv]
  exact mul_neg_of_pos_of_neg u.hε
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (u.etaZ_pos z) u.hkw) hθ) (sub_neg.mpr hx_hi))

/-- **Proposition 4.1(3), Grace Time & ODE Comparison**:
With `x(t) ≥ 0`, Eq. (8) gives `θ̇ ≥ -ε γ θ`, so `θ(t) ≥ θ₀ exp(-ε γ t)`.
On `[0, T_safe(ε)]` where `T_safe(ε) := (1 / (ε γ)) ln(θ₀ / θ_floor)`, we have `θ(t) ≥ θ_floor`.
In particular for `θ_floor = θ_max`, `θ(t) ≥ θ_max > θ_crit(s_crisis, z)` for all `z ∈ I_viable`. -/
theorem grace_time_lower_bound (u : UltrastableParams)
    {θ₀ θ_floor : ℝ} (hθ_floor : u.θ_max ≤ θ_floor) (hθ₀ : θ_floor < θ₀)
    {x θ : ℝ → ℝ} (hθ0_eq : θ 0 = θ₀)
    (hx_nonneg : ∀ t ≥ 0, 0 ≤ x t) (hθ_nonneg : ∀ t ≥ 0, 0 ≤ θ t)
    (hODE : ∀ t ≥ 0, HasDerivAt θ (u.ε * (u.etaZ z * u.k_w * θ t * x t - u.γ * θ t)) t) :
    let T_safe := (1 / (u.ε * u.γ)) * Real.log (θ₀ / θ_floor)
    0 < T_safe ∧
    (∀ t ≥ 0, θ t ≥ θ₀ * Real.exp (-u.ε * u.γ * t)) ∧
    (∀ t ∈ Set.Icc 0 T_safe, θ_floor ≤ θ t) := by
  have hθfl_pos : 0 < θ_floor := lt_of_lt_of_le u.θ_max_pos hθ_floor
  have hθ₀_pos : 0 < θ₀ := lt_trans hθfl_pos hθ₀
  have hεγ : 0 < u.ε * u.γ := mul_pos u.hε u.hγ
  intro T_safe
  have hlog : 0 < Real.log (θ₀ / θ_floor) := Real.log_pos ((one_lt_div hθfl_pos).mpr hθ₀)
  have hTsafe : 0 < T_safe := mul_pos (div_pos one_pos hεγ) hlog
  have hmono : MonotoneOn (fun t => θ t * Real.exp (u.ε * u.γ * t)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht
      exact ((hODE t ht).continuousAt.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hexp : HasDerivAt (fun s => Real.exp (u.ε * u.γ * s))
          (Real.exp (u.ε * u.γ * t) * (u.ε * u.γ)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (u.ε * u.γ)).exp
      exact ((hODE t ht.le).fun_mul hexp).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hexp : HasDerivAt (fun s => Real.exp (u.ε * u.γ * s))
          (Real.exp (u.ε * u.γ * t) * (u.ε * u.γ)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (u.ε * u.γ)).exp
      have hprod := (hODE t ht.le).fun_mul hexp
      rw [hprod.deriv]
      have hcalc : u.ε * (u.etaZ z * u.k_w * θ t * x t - u.γ * θ t) * Real.exp (u.ε * u.γ * t) +
          θ t * (Real.exp (u.ε * u.γ * t) * (u.ε * u.γ)) =
          Real.exp (u.ε * u.γ * t) * (u.ε * u.etaZ z * u.k_w * θ t * x t) := by ring
      rw [hcalc]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_pos u.hε (u.etaZ_pos z)).le u.hkw.le)
          (hθ_nonneg t ht.le)) (hx_nonneg t ht.le))
  have hbound : ∀ t ≥ 0, θ t ≥ θ₀ * Real.exp (-u.ε * u.γ * t) := by
    intro t ht
    have hle := hmono (le_refl (0 : ℝ)) ht ht
    simp only [mul_zero, Real.exp_zero, mul_one, hθ0_eq] at hle
    calc
      θ t = (θ t * Real.exp (u.ε * u.γ * t)) * Real.exp (-u.ε * u.γ * t) := by
        rw [mul_assoc, ← Real.exp_add]
        have hz : u.ε * u.γ * t + -u.ε * u.γ * t = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
      _ ≥ θ₀ * Real.exp (-u.ε * u.γ * t) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  refine ⟨hTsafe, hbound, ?_⟩
  intro t ht
  have hexp_ge : Real.exp (-u.ε * u.γ * T_safe) ≤ Real.exp (-u.ε * u.γ * t) := by
    rw [Real.exp_le_exp]
    nlinarith [ht.2, hεγ]
  have hval : θ₀ * Real.exp (-u.ε * u.γ * T_safe) = θ_floor := by
    have harg : -u.ε * u.γ * T_safe = -Real.log (θ₀ / θ_floor) := by
      dsimp only [T_safe]
      field_simp [u.hε.ne', u.hγ.ne']
    rw [harg, Real.exp_neg, Real.exp_log (div_pos hθ₀_pos hθfl_pos)]
    field_simp [hθ₀_pos.ne', hθfl_pos.ne']
  calc
    θ_floor = θ₀ * Real.exp (-u.ε * u.γ * T_safe) := hval.symm
    _ ≤ θ₀ * Real.exp (-u.ε * u.γ * t) := mul_le_mul_of_nonneg_left hexp_ge hθ₀_pos.le
    _ ≤ θ t := hbound t ht.1

/-- **Proposition 4.1(3), Boundary Degeneracy & Uniform Diffusivity Margin**:
1. At `θ = θ_max` and `|z| = z_viab`, the stress-gate diffusivity vanishes: `x_req(±z_viab) - x*(θ_max) = 0`.
2. Repair: for ANY `θ_floor > θ_max` and `z_target ∈ (0, z_viab]` satisfying
   `x*(θ_floor) < x_req(z_target)` (automatically true for `z_target = z_viab` since
   `x*(θ_floor) < x*_max = x_req(z_viab)`!), we get a strictly positive **uniform** margin
   `δ_margin := x_req(z_target) - x*(θ_floor) > 0` across ALL `|z| ≥ z_target` and ALL `θ ≥ θ_floor`! -/
theorem uniform_diffusivity_repair (u : UltrastableParams)
    (hcrisis : u.s_min < u.s_crisis ∧ u.s_crisis < u.s_critZ u.z₀)
    {θ_floor z_target : ℝ} (hθ_floor : u.θ_max < θ_floor)
    (hz_target_pos : 0 < z_target) (_hz_target_le : z_target ≤ u.z_viab)
    (hgap : (u.toProtocell u.s_crisis u.hscrisis z_target).xStar θ_floor < u.x_reqZ z_target) :
    let p_base := u.toProtocell u.s_crisis u.hscrisis 0
    -- 1. Degeneracy at `(θ_max, z_viab)`:
    u.x_reqZ u.z_viab - p_base.xStar u.θ_max = 0 ∧
    -- 2. Strict uniform diffusivity margin on `|z| ≥ z_target` for all `θ ≥ θ_floor`:
    0 < u.x_reqZ z_target - p_base.xStar θ_floor ∧
    ∀ z θ : ℝ, z_target ≤ |z| → θ_floor ≤ θ →
      u.x_reqZ z_target - p_base.xStar θ_floor ≤ u.x_reqZ z - p_base.xStar θ := by
  intro p_base
  have hθm_eq : p_base.θ_max = u.θ_max := rfl
  have hxstar_eq : ∀ z' θ', (u.toProtocell u.s_crisis u.hscrisis z').xStar θ' = p_base.xStar θ' := by
    intro z' θ'; rfl
  have hdeg : u.x_reqZ u.z_viab - p_base.xStar u.θ_max = 0 := by
    have h1 : u.x_reqZ u.z_viab = (u.toProtocell u.s_crisis u.hscrisis u.z_viab).x_req :=
      (u.toProtocell_x_req_and_s_crit u.hscrisis u.z_viab).1.symm
    have h2 : p_base.xStar u.θ_max = (u.toProtocell u.s_crisis u.hscrisis u.z_viab).xStar u.θ_max := rfl
    rw [h1, h2]
    have h3 := (u.viability_capture_and_locking hcrisis u.θ_max_pos.le (z := u.z_viab) (θ := u.θ_max)).2.2.1
    linarith
  have hmargin : 0 < u.x_reqZ z_target - p_base.xStar θ_floor := by
    rw [← hxstar_eq z_target θ_floor]
    exact sub_pos.mpr hgap
  refine ⟨hdeg, hmargin, ?_⟩
  intro z θ hz hθ
  have hz_sq : z_target ^ 2 ≤ z ^ 2 := by
    rw [← sq_abs z]
    exact sq_le_sq' (by linarith [hz_target_pos]) hz
  have hxreq_le : u.x_reqZ z_target ≤ u.x_reqZ z := by
    unfold x_reqZ
    exact mul_le_mul_of_nonneg_left (by nlinarith [u.hα]) u.x_req0_pos.le
  have hxstar_le : p_base.xStar θ ≤ p_base.xStar θ_floor := by
    have hanti := p_base.xStar_strictAntiOn.antitoneOn
    exact hanti (by rw [hθm_eq]; exact hθ_floor.le) (by rw [hθm_eq]; exact le_trans hθ_floor.le hθ) hθ
  linarith

/-- **Proposition 4.1(3) Asymptotic Markov Step**:
Given expected hitting time `𝔼[τ_hit] ≤ C / σ_explore^2` and safe grace time
`T_safe = ln(θ₀ / θ_floor) / (ε γ)`, Markov's inequality yields
`P(τ_hit ≥ T_safe) ≤ (C γ ε) / (σ_explore^2 ln(θ₀ / θ_floor)) → 0` as `σ_explore^2 / ε → ∞`. -/
theorem markov_rescue_asymptotic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {C γ θ₀ θ_floor : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (hθfl : 0 < θ_floor) (hθ₀ : θ_floor < θ₀)
    {τ_hit : Ω → ℝ≥0∞} (hτ_meas : Measurable τ_hit)
    (σ ε : ℕ → ℝ)
    (h_ratio_tendsto : Filter.Tendsto (fun n : ℕ => (σ n) ^ 2 / (ε n)) atTop atTop)
    (hσ : ∀ n, 0 < σ n) (hε : ∀ n, 0 < ε n)
    (hτ_exp_bound : ∀ n, ∫⁻ ω, τ_hit ω ∂μ ≤ ENNReal.ofReal (C / (σ n) ^ 2)) :
    let T_safe : ℕ → ℝ := fun n => (1 / (ε n * γ)) * Real.log (θ₀ / θ_floor)
    (∀ n, μ {ω | ENNReal.ofReal (T_safe n) ≤ τ_hit ω} ≤
      ENNReal.ofReal ((C * γ / Real.log (θ₀ / θ_floor)) * ((ε n) / (σ n) ^ 2))) ∧
    Filter.Tendsto (fun n => μ {ω | ENNReal.ofReal (T_safe n) ≤ τ_hit ω}) atTop (𝓝 0) := by
  intro T_safe
  have hlog : 0 < Real.log (θ₀ / θ_floor) := Real.log_pos ((one_lt_div hθfl).mpr hθ₀)
  have hTsafe_pos : ∀ n, 0 < T_safe n := fun n =>
    mul_pos (div_pos one_pos (mul_pos (hε n) hγ)) hlog
  have hmarkov : ∀ n, μ {ω | ENNReal.ofReal (T_safe n) ≤ τ_hit ω} ≤
      ENNReal.ofReal ((C * γ / Real.log (θ₀ / θ_floor)) * ((ε n) / (σ n) ^ 2)) := by
    intro n
    have hmul := mul_meas_ge_le_lintegral (μ := μ) hτ_meas (ENNReal.ofReal (T_safe n))
    have hTpos : 0 < ENNReal.ofReal (T_safe n) := ENNReal.ofReal_pos.mpr (hTsafe_pos n)
    have hTne_top : ENNReal.ofReal (T_safe n) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdiv : μ {ω | ENNReal.ofReal (T_safe n) ≤ τ_hit ω} ≤
        (∫⁻ ω, τ_hit ω ∂μ) / ENNReal.ofReal (T_safe n) := by
      rwa [ENNReal.le_div_iff_mul_le (Or.inl hTpos.ne') (Or.inl hTne_top), mul_comm]
    refine hdiv.trans ?_
    have h1 := ENNReal.div_le_div_right (hτ_exp_bound n) (ENNReal.ofReal (T_safe n))
    refine h1.trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (hTsafe_pos n)]
    congr 1
    dsimp only [T_safe]
    field_simp [(hσ n).ne', (hε n).ne', hγ.ne', hlog.ne']
  refine ⟨hmarkov, ?_⟩
  have hinv_tend : Filter.Tendsto (fun n : ℕ => (ε n) / (σ n) ^ 2) atTop (𝓝 0) := by
    have hinv : (fun n : ℕ => (ε n) / (σ n) ^ 2) = (fun n => ((σ n) ^ 2 / (ε n))⁻¹) := by
      ext n
      rw [inv_div]
    rw [hinv]
    exact tendsto_inv_atTop_zero.comp h_ratio_tendsto
  have hreal_tend : Filter.Tendsto
      (fun n : ℕ => (C * γ / Real.log (θ₀ / θ_floor)) * ((ε n) / (σ n) ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hinv_tend
  have henn_tend : Filter.Tendsto
      (fun n : ℕ => ENNReal.ofReal ((C * γ / Real.log (θ₀ / θ_floor)) * ((ε n) / (σ n) ^ 2)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hreal_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henn_tend
    (fun _ => zero_le) hmarkov

end UltrastableParams

end LoopVerify

end
