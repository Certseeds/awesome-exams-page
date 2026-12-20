module

public import awesome_exams.ma117.final.y2021_fall.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p6

public section

private lemma cos_half_identity (θ : ℝ) :
    Real.sin θ ^ 2 + (1 + Real.cos θ) ^ 2 = 4 * Real.cos (θ / 2) ^ 2 := by
  have hsum : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcs0 := Real.cos_two_mul (x := θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hcs0
  have h1 : Real.sin θ ^ 2 + (1 + Real.cos θ) ^ 2 = 2 * (1 + Real.cos θ) := by
    have : Real.sin θ ^ 2 + (1 + Real.cos θ) ^ 2 =
        (Real.sin θ ^ 2 + Real.cos θ ^ 2) + 1 + 2 * Real.cos θ := by ring
    rw [this, hsum]
    ring
  rw [h1, hcs0]
  ring

private lemma dist_AB (R θ : ℝ) (hR : 0 < R) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    euclidDist (triA R) (triB R θ) = 2 * R * Real.cos (θ / 2) := by
  have htrig := cos_half_identity θ
  have hcoshalf : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg : (0 - R * Real.sin θ) ^ 2 + (R - -(R * Real.cos θ)) ^ 2 =
      (2 * R * Real.cos (θ / 2)) ^ 2 := by
    have h : (0 - R * Real.sin θ) ^ 2 + (R - -(R * Real.cos θ)) ^ 2 =
        R ^ 2 * (Real.sin θ ^ 2 + (1 + Real.cos θ) ^ 2) := by ring
    rw [h, htrig]
    ring
  unfold euclidDist triA triB
  rw [harg, Real.sqrt_sq_eq_abs]
  have hnonneg : 0 ≤ 2 * R * Real.cos (θ / 2) := by positivity
  rw [abs_of_nonneg hnonneg]

private lemma dist_AC (R θ : ℝ) (hR : 0 < R) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    euclidDist (triA R) (triC R θ) = 2 * R * Real.cos (θ / 2) := by
  have htrig := cos_half_identity θ
  have hcoshalf : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg : (0 - -(R * Real.sin θ)) ^ 2 + (R - -(R * Real.cos θ)) ^ 2 =
      (2 * R * Real.cos (θ / 2)) ^ 2 := by
    have h : (0 - -(R * Real.sin θ)) ^ 2 + (R - -(R * Real.cos θ)) ^ 2 =
        R ^ 2 * (Real.sin θ ^ 2 + (1 + Real.cos θ) ^ 2) := by ring
    rw [h, htrig]
    ring
  unfold euclidDist triA triC
  rw [harg, Real.sqrt_sq_eq_abs]
  have hnonneg : 0 ≤ 2 * R * Real.cos (θ / 2) := by positivity
  rw [abs_of_nonneg hnonneg]

private lemma dist_BC (R θ : ℝ) (hR : 0 < R) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    euclidDist (triB R θ) (triC R θ) = 2 * R * Real.sin θ := by
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have harg : (R * Real.sin θ - -(R * Real.sin θ)) ^ 2 +
      (-(R * Real.cos θ) - -(R * Real.cos θ)) ^ 2 = (2 * R * Real.sin θ) ^ 2 := by
    ring
  unfold euclidDist triB triC
  rw [harg, Real.sqrt_sq_eq_abs]
  have hnonneg : 0 ≤ 2 * R * Real.sin θ := by positivity
  rw [abs_of_nonneg hnonneg]

private lemma perim_bound (R θ : ℝ) (hR : 0 < R) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    perim6 R θ ≤ 3 * Real.sqrt 3 * R := by
  let t : ℝ := θ / 2
  have ht0 : 0 ≤ t := by simp [t]; linarith
  have htpi2 : t ≤ Real.pi / 2 := by simp [t]; linarith [Real.pi_pos]
  have htpi : t ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi
  have hcos_nonneg : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht0], htpi2⟩
  have hsum : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hAB := dist_AB R θ hR hθ0 hθπ
  have hAC := dist_AC R θ hR hθ0 hθπ
  have hBC := dist_BC R θ hR hθ0 hθπ
  have hsinθ : Real.sin θ = 2 * Real.sin t * Real.cos t := by
    have h := Real.sin_two_mul t
    rw [show 2 * t = θ by simp [t]; ring] at h
    exact h
  have hperim : perim6 R θ = 4 * R * Real.cos t * (1 + Real.sin t) := by
    unfold perim6
    rw [hAB, hAC, hBC, hsinθ]
    simp [t]
    ring
  have hfactor : 27 - 16 * (1 - Real.sin t ^ 2) * (1 + Real.sin t) ^ 2 =
      (2 * Real.sin t - 1) ^ 2 * (4 * Real.sin t ^ 2 + 12 * Real.sin t + 11) := by ring
  have hnonneg : 0 ≤ (2 * Real.sin t - 1) ^ 2 *
      (4 * Real.sin t ^ 2 + 12 * Real.sin t + 11) := by
    apply mul_nonneg (sq_nonneg _)
    have hq : 4 * Real.sin t ^ 2 + 12 * Real.sin t + 11 =
        (2 * Real.sin t + 3) ^ 2 + 2 := by ring
    rw [hq]
    nlinarith [sq_nonneg (2 * Real.sin t + 3)]
  have hs_bound : 16 * Real.cos t ^ 2 * (1 + Real.sin t) ^ 2 ≤ 27 := by
    have hcos2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith
    rw [hcos2]
    linarith
  have hsq_bound : (4 * Real.cos t * (1 + Real.sin t)) ^ 2 ≤ (3 * Real.sqrt 3) ^ 2 := by
    calc (4 * Real.cos t * (1 + Real.sin t)) ^ 2
        = 16 * Real.cos t ^ 2 * (1 + Real.sin t) ^ 2 := by ring
      _ ≤ 27 := hs_bound
      _ = (3 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
  have hleft_nonneg : 0 ≤ 4 * Real.cos t * (1 + Real.sin t) := by positivity
  have hright_nonneg : 0 ≤ 3 * Real.sqrt 3 := by positivity
  have hlin : 4 * Real.cos t * (1 + Real.sin t) ≤ 3 * Real.sqrt 3 := by
    have hab := (sq_le_sq.mp hsq_bound)
    rwa [abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg] at hab
  rw [hperim]
  have hleft_eq : 4 * R * Real.cos t * (1 + Real.sin t) =
      R * (4 * Real.cos t * (1 + Real.sin t)) := by ring
  rw [hleft_eq]
  have h := mul_le_mul_of_nonneg_left hlin (le_of_lt hR)
  have hrw : R * (3 * Real.sqrt 3) = 3 * Real.sqrt 3 * R := by ring
  rwa [hrw] at h

private lemma perim_eq_max_iff (R θ : ℝ) (hR : 0 < R) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hperim_pi3 : perim6 R (Real.pi / 3) = 3 * Real.sqrt 3 * R) :
    perim6 R θ = 3 * Real.sqrt 3 * R ↔ θ = Real.pi / 3 := by
  constructor
  · intro heq
    let t : ℝ := θ / 2
    have ht0 : 0 ≤ t := by simp only [t]; linarith [hθ.1]
    have htpi2 : t ≤ Real.pi / 2 := by simp only [t]; linarith [hθ.2]
    have hAB := dist_AB R θ hR hθ.1 hθ.2
    have hAC := dist_AC R θ hR hθ.1 hθ.2
    have hBC := dist_BC R θ hR hθ.1 hθ.2
    have hsinθ : Real.sin θ = 2 * Real.sin t * Real.cos t := by
      have h := Real.sin_two_mul t
      rw [show 2 * t = θ by simp only [t]; ring] at h
      exact h
    have hperim : perim6 R θ = 4 * R * Real.cos t * (1 + Real.sin t) := by
      unfold perim6
      rw [hAB, hAC, hBC, hsinθ]
      simp only [t]
      ring
    have h4 : 4 * Real.cos t * (1 + Real.sin t) = 3 * Real.sqrt 3 := by
      have hmul : R * (4 * Real.cos t * (1 + Real.sin t)) = R * (3 * Real.sqrt 3) := by
        linarith
      exact mul_left_cancel₀ hR.ne' hmul
    have hsq : (4 * Real.cos t * (1 + Real.sin t)) ^ 2 = 27 := by
      rw [h4, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hcos2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    have hzero : (2 * Real.sin t - 1) ^ 2 * (4 * Real.sin t ^ 2 + 12 * Real.sin t + 11) = 0 := by
      have h1 : 16 * (1 - Real.sin t ^ 2) * (1 + Real.sin t) ^ 2 = 27 := by
        rw [← hcos2]
        linarith [show (4 * Real.cos t * (1 + Real.sin t)) ^ 2 =
          16 * Real.cos t ^ 2 * (1 + Real.sin t) ^ 2 by ring]
      nlinarith
    have hqpos : 0 < 4 * Real.sin t ^ 2 + 12 * Real.sin t + 11 := by
      nlinarith [sq_nonneg (2 * Real.sin t + 3)]
    have hsint : Real.sin t = 1 / 2 := by
      rcases mul_eq_zero.mp hzero with hsq0 | hq0
      · have hlin : 2 * Real.sin t - 1 = 0 := sq_eq_zero_iff.mp hsq0
        linarith
      · linarith
    have ht_eq : t = Real.pi / 6 := by
      have hsin_eq : Real.sin t = Real.sin (Real.pi / 6) := by
        rw [hsint, Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin.injOn
        ⟨by linarith [Real.pi_pos], htpi2⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        hsin_eq
    have : θ / 2 = Real.pi / 6 := ht_eq
    linarith
  · intro h
    rw [h]
    exact hperim_pi3

private lemma general_isosceles_bound (R : ℝ) (hR : 0 < R) (A B C : ℝ × ℝ)
    (hA : A.1 ^ 2 + A.2 ^ 2 = R ^ 2)
    (hB : B.1 ^ 2 + B.2 ^ 2 = R ^ 2)
    (hC : C.1 ^ 2 + C.2 ^ 2 = R ^ 2)
    (hiso : euclidDist A B = euclidDist A C) :
    euclidDist A B + euclidDist A C + euclidDist B C ≤ 3 * Real.sqrt 3 * R := by
  let u₁ : ℝ := A.1 / R
  let u₂ : ℝ := A.2 / R
  have hu : u₁ ^ 2 + u₂ ^ 2 = 1 := by
    simp only [u₁, u₂]
    field_simp [hR.ne']
    exact hA
  let pB : ℝ := (B.1 * u₁ + B.2 * u₂) / R
  let qB : ℝ := (-B.1 * u₂ + B.2 * u₁) / R
  let pC : ℝ := (C.1 * u₁ + C.2 * u₂) / R
  let qC : ℝ := (-C.1 * u₂ + C.2 * u₁) / R
  have hpqB : pB ^ 2 + qB ^ 2 = 1 := by
    simp only [pB, qB]
    field_simp [hR.ne']
    rw [← mul_one (R ^ 2), ← hu, ← hB]
    ring
  have hpqC : pC ^ 2 + qC ^ 2 = 1 := by
    simp only [pC, qC]
    field_simp [hR.ne']
    rw [← mul_one (R ^ 2), ← hu, ← hC]
    ring
  have hAB_sq : (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 = 2 * R ^ 2 * (1 - pB) := by
    have hdot : A.1 * B.1 + A.2 * B.2 = R ^ 2 * pB := by
      simp only [pB, u₁, u₂]
      field_simp [hR.ne']
    linarith [show (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 =
      (A.1 ^ 2 + A.2 ^ 2) + (B.1 ^ 2 + B.2 ^ 2) - 2 * (A.1 * B.1 + A.2 * B.2) by ring]
  have hAC_sq : (A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2 = 2 * R ^ 2 * (1 - pC) := by
    have hdot : A.1 * C.1 + A.2 * C.2 = R ^ 2 * pC := by
      simp only [pC, u₁, u₂]
      field_simp [hR.ne']
    linarith [show (A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2 =
      (A.1 ^ 2 + A.2 ^ 2) + (C.1 ^ 2 + C.2 ^ 2) - 2 * (A.1 * C.1 + A.2 * C.2) by ring]
  have hp_eq : pB = pC := by
    have hsq_eq : (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 =
        (A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2 := by
      have h1 : euclidDist A B ^ 2 = euclidDist A C ^ 2 := by rw [hiso]
      unfold euclidDist at h1
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
    rw [hAB_sq, hAC_sq] at hsq_eq
    have hR2 : (2 * R ^ 2) ≠ 0 := by positivity
    have h1p : 1 - pB = 1 - pC := mul_left_cancel₀ hR2 hsq_eq
    linarith
  have hBC_sq : (B.1 - C.1) ^ 2 + (B.2 - C.2) ^ 2 = R ^ 2 * (qB - qC) ^ 2 := by
    have hrot : ((B.1 - C.1) ^ 2 + (B.2 - C.2) ^ 2) * (u₁ ^ 2 + u₂ ^ 2) =
        ((B.1 - C.1) * u₁ + (B.2 - C.2) * u₂) ^ 2 +
        (-(B.1 - C.1) * u₂ + (B.2 - C.2) * u₁) ^ 2 := by ring
    rw [hu, mul_one] at hrot
    have h1 : (B.1 - C.1) * u₁ + (B.2 - C.2) * u₂ = R * (pB - pC) := by
      simp only [pB, pC]
      field_simp [hR.ne']
      ring
    have h2 : -(B.1 - C.1) * u₂ + (B.2 - C.2) * u₁ = R * (qB - qC) := by
      simp only [qB, qC]
      field_simp [hR.ne']
      ring
    rw [hrot, h1, h2, hp_eq]
    ring
  have hq_cases : qB = qC ∨ qB = -qC := by
    have hqsq : qB ^ 2 = qC ^ 2 := by
      rw [← hp_eq] at hpqC
      linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hqsq
  rcases hq_cases with hqeq | hqneg
  · have hBC0 : euclidDist B C = 0 := by
      unfold euclidDist
      rw [hBC_sq, hqeq]
      simp
    have hpB_ge : -1 ≤ pB := by nlinarith [sq_nonneg qB, hpqB]
    have hAB_le : euclidDist A B ≤ 2 * R := by
      unfold euclidDist
      rw [hAB_sq]
      calc Real.sqrt (2 * R ^ 2 * (1 - pB))
          ≤ Real.sqrt ((2 * R) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [sq_nonneg R]
        _ = 2 * R := Real.sqrt_sq (by positivity)
    have h4_le : (4 : ℝ) ≤ 3 * Real.sqrt 3 := by
      have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hab := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 3)] at hab
    nlinarith [hiso, hBC0, hAB_le, h4_le]
  · let θ : ℝ := Real.arccos (-pB)
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg (-pB)
    have hθπ : θ ≤ Real.pi := Real.arccos_le_pi (-pB)
    have hpB_le : |pB| ≤ 1 := by
      have hsq : pB ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg qB, hpqB]
      simpa using sq_le_sq.mp hsq
    have hcosθ : Real.cos θ = -pB :=
      Real.cos_arccos (by linarith [(abs_le.mp hpB_le).2]) (by linarith [(abs_le.mp hpB_le).1])
    have hsin2 : Real.sin θ ^ 2 = 1 - pB ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [hcosθ] at hsc
      linarith
    have hAB_eq : euclidDist A B = euclidDist (triA R) (triB R θ) := by
      unfold euclidDist triA triB
      congr 1
      rw [hAB_sq]
      calc 2 * R ^ 2 * (1 - pB)
          = R ^ 2 * (1 + 1 + 2 * (-pB)) := by ring
        _ = R ^ 2 * ((Real.sin θ ^ 2 + Real.cos θ ^ 2) + 1 + 2 * Real.cos θ) := by
            rw [Real.sin_sq_add_cos_sq θ, hcosθ]
        _ = (0 - R * Real.sin θ) ^ 2 + (R - -(R * Real.cos θ)) ^ 2 := by ring
    have hAC_eq : euclidDist A C = euclidDist (triA R) (triC R θ) := by
      unfold euclidDist triA triC
      congr 1
      rw [hAC_sq, ← hp_eq]
      calc 2 * R ^ 2 * (1 - pB)
          = R ^ 2 * (1 + 1 + 2 * (-pB)) := by ring
        _ = R ^ 2 * ((Real.sin θ ^ 2 + Real.cos θ ^ 2) + 1 + 2 * Real.cos θ) := by
            rw [Real.sin_sq_add_cos_sq θ, hcosθ]
        _ = (0 - -(R * Real.sin θ)) ^ 2 + (R - -(R * Real.cos θ)) ^ 2 := by ring
    have hBC_eq : euclidDist B C = euclidDist (triB R θ) (triC R θ) := by
      unfold euclidDist triB triC
      congr 1
      rw [hBC_sq, hqneg]
      have hq2 : qC ^ 2 = 1 - pB ^ 2 := by
        rw [← hp_eq] at hpqC
        linarith
      calc R ^ 2 * (-qC - qC) ^ 2
          = 4 * R ^ 2 * qC ^ 2 := by ring
        _ = 4 * R ^ 2 * Real.sin θ ^ 2 := by rw [hq2, hsin2]
        _ = (R * Real.sin θ - -(R * Real.sin θ)) ^ 2 +
              (-(R * Real.cos θ) - -(R * Real.cos θ)) ^ 2 := by ring
    have hperim_eq : euclidDist A B + euclidDist A C + euclidDist B C = perim6 R θ := by
      unfold perim6
      rw [hAB_eq, hAC_eq, hBC_eq]
    rw [hperim_eq]
    exact perim_bound R θ hR hθ0 hθπ

theorem p6 : p6_stmt := by
  unfold p6_stmt
  intro R hR
  have hle : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have hge : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hbound : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi → perim6 R θ ≤ 3 * Real.sqrt 3 * R :=
    fun θ h0 h1 => perim_bound R θ hR h0 h1
  have hAB : euclidDist (triA R) (triB R (Real.pi / 3)) = Real.sqrt 3 * R := by
    rw [dist_AB R (Real.pi / 3) hR hle hge]
    have harg : Real.pi / 3 / 2 = Real.pi / 6 := by ring
    rw [harg, Real.cos_pi_div_six]
    ring
  have hAC : euclidDist (triA R) (triC R (Real.pi / 3)) = Real.sqrt 3 * R := by
    rw [dist_AC R (Real.pi / 3) hR hle hge]
    have harg : Real.pi / 3 / 2 = Real.pi / 6 := by ring
    rw [harg, Real.cos_pi_div_six]
    ring
  have hBC : euclidDist (triB R (Real.pi / 3)) (triC R (Real.pi / 3)) = Real.sqrt 3 * R := by
    rw [dist_BC R (Real.pi / 3) hR hle hge, Real.sin_pi_div_three]
    ring
  have hperim : perim6 R (Real.pi / 3) = 3 * Real.sqrt 3 * R := by
    unfold perim6
    rw [hAB, hAC, hBC]
    ring
  have huniq : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      perim6 R θ = 3 * Real.sqrt 3 * R ↔ θ = Real.pi / 3 :=
    fun θ hθ => perim_eq_max_iff R θ hR hθ hperim
  have hgen : ∀ A B C : ℝ × ℝ,
      A.1 ^ 2 + A.2 ^ 2 = R ^ 2 →
      B.1 ^ 2 + B.2 ^ 2 = R ^ 2 →
      C.1 ^ 2 + C.2 ^ 2 = R ^ 2 →
      euclidDist A B = euclidDist A C →
      euclidDist A B + euclidDist A C + euclidDist B C ≤ 3 * Real.sqrt 3 * R :=
    fun A B C hA hB hC hiso => general_isosceles_bound R hR A B C hA hB hC hiso
  exact ⟨hbound, huniq, hgen, ⟨hAB, hAC, hBC⟩, hperim⟩


end

end awesome_exams.ma117.final.y2021_fall.p6
