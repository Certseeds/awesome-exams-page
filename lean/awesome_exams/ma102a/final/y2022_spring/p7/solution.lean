module

public import awesome_exams.ma102a.final.y2022_spring.p7.statement
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2022_spring.p7

open MeasureTheory Filter Set
open scoped Topology Interval

public section

/-! # 第 7 题解答 -/

private lemma sqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := by
  rw [Real.sq_sqrt]; norm_num

private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)

private lemma lineIntegral7_step :
    lineIntegral7 = -(∫ θ in (0 : ℝ)..(2 * Real.pi),
      1 / (2 + Real.sqrt 3 * Real.cos θ)) := by
  unfold lineIntegral7
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro θ _
  have hdx : deriv (fun s : ℝ => (ellipseCurve7 s).1) θ = -2 * Real.sin θ := by
    have h : HasDerivAt (fun s : ℝ => 2 * Real.cos s) (2 * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul 2
    have h2 : HasDerivAt (fun s : ℝ => Real.sqrt 3 + 2 * Real.cos s)
        (2 * (-Real.sin θ)) θ := h.const_add (Real.sqrt 3)
    have hfun : (fun s : ℝ => (ellipseCurve7 s).1) =
        fun s : ℝ => Real.sqrt 3 + 2 * Real.cos s := by ext s; rfl
    rw [hfun, h2.deriv]
    ring
  have hdy : deriv (fun s : ℝ => (ellipseCurve7 s).2) θ = Real.cos θ := by
    have h := (Real.hasDerivAt_sin θ)
    have hfun : (fun s : ℝ => (ellipseCurve7 s).2) = fun s : ℝ => Real.sin s := by ext s; rfl
    rw [hfun]
    exact h.deriv
  dsimp only
  rw [hdx, hdy]
  dsimp [ellipseCurve7]
  have hs2 : (Real.sqrt 3) ^ 2 = 3 := sqrt3_sq
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  have hpos : 2 + Real.sqrt 3 * Real.cos θ ≠ 0 := by
    have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hs_lt2 : Real.sqrt 3 < 2 := by nlinarith [sqrt3_pos]
    nlinarith [hcos, sqrt3_pos, hs_lt2]
  have hnum : Real.sin θ * (-2 * Real.sin θ) -
      (Real.sqrt 3 + 2 * Real.cos θ) * Real.cos θ =
      -(2 + Real.sqrt 3 * Real.cos θ) := by
    nlinarith [hs2, hsin]
  have hden : (Real.sqrt 3 + 2 * Real.cos θ) ^ 2 + Real.sin θ ^ 2 =
      (2 + Real.sqrt 3 * Real.cos θ) ^ 2 := by
    nlinarith [hs2, hsin]
  rw [hnum, hden]
  field_simp [hpos]

private noncomputable def csqrt3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

private noncomputable def cinvsqrt3 : ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ)

private lemma csqrt3_sq : csqrt3 ^ 2 = 3 := by
  dsimp [csqrt3]
  rw [← Complex.ofReal_pow, sqrt3_sq]
  norm_num

private lemma csqrt3_ne_zero : csqrt3 ≠ 0 := by
  dsimp [csqrt3]
  exact_mod_cast ne_of_gt sqrt3_pos

private lemma csqrt3_mul_cinvsqrt3 : csqrt3 * cinvsqrt3 = 1 := by
  dsimp [csqrt3, cinvsqrt3]
  rw [← Complex.ofReal_mul, one_div, mul_inv_cancel₀ (ne_of_gt sqrt3_pos), Complex.ofReal_one]

private noncomputable def f7 (z : ℂ) : ℂ :=
  2 / (Complex.I * (csqrt3 * z ^ 2 + 4 * z + csqrt3))

private noncomputable def r1 : ℂ := -cinvsqrt3
private noncomputable def r2 : ℂ := -csqrt3

private lemma f7_partial (z : ℂ) (hz1 : z ≠ r1) (hz2 : z ≠ r2) :
    f7 z = (-Complex.I) * (z - r1)⁻¹ + Complex.I * (z - r2)⁻¹ := by
  have hz1' : z - r1 ≠ 0 := sub_ne_zero.mpr hz1
  have hz2' : z - r2 ≠ 0 := sub_ne_zero.mpr hz2
  have hcinv : cinvsqrt3 = csqrt3⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm, csqrt3_mul_cinvsqrt3])
  have hfac : z * (csqrt3 * z + 4) + csqrt3 = csqrt3 * (z - r1) * (z - r2) := by
    dsimp [r1, r2]
    have hcoef : csqrt3 * (csqrt3 + cinvsqrt3) = 4 := by
      rw [mul_add, ← pow_two, csqrt3_sq, csqrt3_mul_cinvsqrt3]
      norm_num
    have hconst : csqrt3 * (cinvsqrt3 * csqrt3) = csqrt3 := by
      rw [mul_comm cinvsqrt3 csqrt3, csqrt3_mul_cinvsqrt3, mul_one]
    calc
      z * (csqrt3 * z + 4) + csqrt3 = csqrt3 * z ^ 2 + 4 * z + csqrt3 := by ring
      _ = csqrt3 * z ^ 2 + (csqrt3 * (csqrt3 + cinvsqrt3)) * z +
        csqrt3 * (cinvsqrt3 * csqrt3) := by rw [hcoef, hconst]
      _ = csqrt3 * (z - -cinvsqrt3) * (z - -csqrt3) := by
        rw [show z - -cinvsqrt3 = z + cinvsqrt3 by ring,
          show z - -csqrt3 = z + csqrt3 by ring]
        ring
  have hden_ne : z * (csqrt3 * z + 4) + csqrt3 ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero csqrt3_ne_zero hz1') hz2'
  unfold f7
  rw [div_eq_mul_inv]
  field_simp [csqrt3_ne_zero, hz1', hz2', Complex.I_ne_zero]
  rw [Complex.I_sq]
  rw [hfac]
  dsimp [r1, r2]
  rw [hcinv]
  field_simp [csqrt3_ne_zero]
  ring_nf
  have h3 : csqrt3 ^ 3 = 3 * csqrt3 := by rw [pow_succ, csqrt3_sq]
  have h4 : csqrt3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, csqrt3_sq]
    norm_num
  rw [h3, h4, csqrt3_sq]
  ring


private lemma norm_csqrt3 : ‖csqrt3‖ = Real.sqrt 3 := by
  dsimp [csqrt3]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos sqrt3_pos]

private lemma norm_cinvsqrt3 : ‖cinvsqrt3‖ = 1 / Real.sqrt 3 := by
  dsimp [cinvsqrt3]
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) sqrt3_pos)]

private lemma norm_r1 : ‖r1‖ = 1 / Real.sqrt 3 := by
  dsimp [r1]
  rw [norm_neg, norm_cinvsqrt3]

private lemma norm_r2 : ‖r2‖ = Real.sqrt 3 := by
  dsimp [r2]
  rw [norm_neg, norm_csqrt3]

private lemma sqrt3_gt_one : 1 < Real.sqrt 3 := by
  nlinarith [sqrt3_pos, sqrt3_sq]

private lemma norm_r1_lt_one : ‖r1‖ < 1 := by
  rw [norm_r1]
  rw [div_lt_one sqrt3_pos]
  exact sqrt3_gt_one

private lemma norm_r2_gt_one : 1 < ‖r2‖ := by
  rw [norm_r2]
  exact sqrt3_gt_one

private lemma r1_mem_ball : r1 ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_eq_norm, sub_zero]
  exact norm_r1_lt_one

private lemma not_mem_sphere_r1 {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z ≠ r1 := by
  intro h
  have hn : ‖z‖ = 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero] at hz
    exact hz
  have hr : ‖r1‖ = 1 := by rw [← h]; exact hn
  have := norm_r1_lt_one
  linarith

private lemma not_mem_sphere_r2 {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z ≠ r2 := by
  intro h
  have hn : ‖z‖ = 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero] at hz
    exact hz
  have hr : ‖r2‖ = 1 := by rw [← h]; exact hn
  have := norm_r2_gt_one
  linarith


private lemma circleIntegral_inv_r2_zero :
    (∮ z in C(0, 1), (z - r2)⁻¹) = 0 := by
  have hcont : ContinuousOn (fun z : ℂ => (z - r2)⁻¹) (Metric.closedBall (0 : ℂ) 1) := by
    apply ContinuousOn.inv₀
    · exact (continuousOn_id.sub continuousOn_const)
    · intro z hz
      have hznorm : ‖z‖ ≤ 1 := by
        have := Metric.mem_closedBall.mp hz
        simpa [dist_eq_norm, sub_zero] using this
      intro hzr
      have hz_eq : z = r2 := sub_eq_zero.mp hzr
      have hrnorm : ‖r2‖ ≤ 1 := by rw [← hz_eq]; exact hznorm
      have := norm_r2_gt_one
      linarith
  apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    (by norm_num : (0 : ℝ) ≤ 1) countable_empty
  · exact hcont
  · intro z hz
    have hznorm : ‖z‖ < 1 := by
      have := Metric.mem_ball.mp hz.1
      simpa [dist_eq_norm, sub_zero] using this
    have hzr : z - r2 ≠ 0 := by
      intro h
      have hz_eq : z = r2 := sub_eq_zero.mp h
      have hrnorm : ‖r2‖ < 1 := by rw [← hz_eq]; exact hznorm
      have := norm_r2_gt_one
      linarith
    exact (differentiableAt_id.sub_const r2).inv hzr

private lemma circleIntegrable_mul_inv {w : ℂ} (hw : w ∉ Metric.sphere (0 : ℂ) 1) (a : ℂ) :
    CircleIntegrable (fun z : ℂ => a * (z - w)⁻¹) 0 1 := by
  apply ContinuousOn.circleIntegrable (by norm_num : (0 : ℝ) ≤ 1)
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
  intro z hz
  change z - w ≠ 0
  intro h
  have hzw : z = w := sub_eq_zero.mp h
  exact hw (hzw ▸ hz)

private lemma r1_not_mem_sphere : r1 ∉ Metric.sphere (0 : ℂ) 1 :=
  fun h => not_mem_sphere_r1 h rfl

private lemma r2_not_mem_sphere : r2 ∉ Metric.sphere (0 : ℂ) 1 :=
  fun h => not_mem_sphere_r2 h rfl

private lemma circleIntegral_f7 :
    (∮ z in C(0, 1), f7 z) = (2 * (Real.pi : ℂ)) := by
  have hcongr : (∮ z in C(0, 1), f7 z) =
      ∮ z in C(0, 1), ((-Complex.I) * (z - r1)⁻¹ + Complex.I * (z - r2)⁻¹) := by
    apply circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 1)
    intro z hz
    exact f7_partial z (not_mem_sphere_r1 hz) (not_mem_sphere_r2 hz)
  rw [hcongr]
  have hA : CircleIntegrable (fun z : ℂ => (-Complex.I) * (z - r1)⁻¹) 0 1 :=
    circleIntegrable_mul_inv r1_not_mem_sphere (-Complex.I)
  have hB : CircleIntegrable (fun z : ℂ => Complex.I * (z - r2)⁻¹) 0 1 :=
    circleIntegrable_mul_inv r2_not_mem_sphere Complex.I
  rw [circleIntegral.integral_add hA hB]
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  rw [circleIntegral.integral_sub_inv_of_mem_ball r1_mem_ball,
    circleIntegral_inv_r2_zero]
  rw [mul_zero, add_zero]
  rw [show (-Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) by
    ring_nf
    rw [Complex.I_sq]
    ring]


private lemma intervalIntegral_cast_eq_circle :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 / (2 + Real.sqrt 3 * Real.cos θ) : ℝ) : ℂ)) =
      ∮ z in C(0, 1), f7 z := by
  rw [circleIntegral]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [deriv_circleMap]
  rw [smul_eq_mul]
  let z : ℂ := circleMap 0 1 θ
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    rw [norm_circleMap_zero]
    norm_num
  have hz_ne : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz_norm
    norm_num at hz_norm
  have hz_re : z.re = Real.cos θ := by
    dsimp [z]
    exact circleMap_zero_re 1 θ |>.trans (by norm_num)
  have hz_im : z.im = Real.sin θ := by
    dsimp [z]
    exact circleMap_zero_im 1 θ |>.trans (by norm_num)
  have hz_inv : z⁻¹ = starRingEnd ℂ z := Complex.inv_eq_conj hz_norm
  have hz_inv_re : z⁻¹.re = Real.cos θ := by
    rw [hz_inv, Complex.conj_re, hz_re]
  have hz_inv_im : z⁻¹.im = -Real.sin θ := by
    rw [hz_inv, Complex.conj_im, hz_im]
  have hz_sum : z + z⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re, hz_re, hz_inv_re]
      ring
    · rw [Complex.add_im, Complex.ofReal_im, hz_im, hz_inv_im]
      ring
  have hz_inv_mul : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
  have hleft : z * (csqrt3 * z + 4 + csqrt3 * z⁻¹) =
      csqrt3 * z ^ 2 + 4 * z + csqrt3 := by
    calc
      z * (csqrt3 * z + 4 + csqrt3 * z⁻¹)
        = csqrt3 * z ^ 2 + 4 * z + csqrt3 * (z * z⁻¹) := by ring
      _ = csqrt3 * z ^ 2 + 4 * z + csqrt3 := by rw [hz_inv_mul, mul_one]
  have hinner : csqrt3 * z + 4 + csqrt3 * z⁻¹ =
      ((2 * (2 + Real.sqrt 3 * Real.cos θ) : ℝ) : ℂ) := by
    calc
      csqrt3 * z + 4 + csqrt3 * z⁻¹
        = csqrt3 * (z + z⁻¹) + 4 := by ring
      _ = csqrt3 * ((2 * Real.cos θ : ℝ) : ℂ) + 4 := by rw [hz_sum]
      _ = ((2 * (2 + Real.sqrt 3 * Real.cos θ) : ℝ) : ℂ) := by
        dsimp [csqrt3]
        push_cast
        ring
  have hpoly : csqrt3 * z ^ 2 + 4 * z + csqrt3 =
      ((2 * (2 + Real.sqrt 3 * Real.cos θ) : ℝ) : ℂ) * z := by
    rw [← hleft, hinner]
    ring
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hslt2 : Real.sqrt 3 < 2 := by nlinarith [sqrt3_pos, sqrt3_sq]
  have hbase_pos : 0 < 2 + Real.sqrt 3 * Real.cos θ := by
    nlinarith [hcos, sqrt3_pos, hslt2]
  have hSne : ((2 * (2 + Real.sqrt 3 * Real.cos θ) : ℝ) : ℂ) ≠ 0 := by
    have h : (2 * (2 + Real.sqrt 3 * Real.cos θ) : ℝ) ≠ 0 :=
      mul_ne_zero two_ne_zero (ne_of_gt hbase_pos)
    exact_mod_cast h
  have hbaseC_ne : ((2 + Real.sqrt 3 * Real.cos θ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hbase_pos)
  dsimp [f7]
  rw [hpoly]
  -- factor cast of multiplication
  have hcast : ((2 * (2 + Real.sqrt 3 * Real.cos θ) : ℝ) : ℂ) =
      (2 : ℂ) * ((2 + Real.sqrt 3 * Real.cos θ : ℝ) : ℂ) := by push_cast; ring
  rw [hcast]
  field_simp [Complex.I_ne_zero, hz_ne, hbaseC_ne]
  have hcastdiv : ((1 / (2 + Real.sqrt 3 * Real.cos θ) : ℝ) : ℂ) *
      ((2 + Real.sqrt 3 * Real.cos θ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (ne_of_gt hbase_pos), Complex.ofReal_one]
  rw [hcastdiv, one_mul]


theorem p7_proof : p7_stmt := by
  change lineIntegral7 = -(2 * Real.pi)
  rw [lineIntegral7_step]
  let F : ℝ → ℝ := fun θ => 1 / (2 + Real.sqrt 3 * Real.cos θ)
  have hcast : (((∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) := by
    have h1 : (((∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) : ℝ) : ℂ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((F θ : ℝ) : ℂ) :=
      (intervalIntegral.integral_ofReal (f := F)).symm
    rw [h1]
    have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ((F θ : ℝ) : ℂ)) =
        ∮ z in C(0, 1), f7 z := by
      simpa [F] using intervalIntegral_cast_eq_circle
    rw [h2, circleIntegral_f7]
  have hreal : (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) = 2 * Real.pi := by
    apply Complex.ofReal_injective
    simpa using hcast
  change -(∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) = -(2 * Real.pi)
  rw [hreal]

theorem p7 : p7_stmt := p7_proof

theorem ellipseCurve7_image_Ico :
    ellipseCurve7 '' Set.Ico 0 (2 * Real.pi) = ellipse7 := by
  apply Set.Subset.antisymm
  · rintro p ⟨θ, hθ, rfl⟩
    rw [Set.mem_Ico] at hθ
    simp only [ellipse7, mem_ofPred_eq, ellipseCurve7]
    have hsin := Real.sin_sq θ
    have hs := sqrt3_sq
    nlinarith
  · intro p hp
    simp only [ellipse7, mem_ofPred_eq] at hp
    let w : ℂ := ⟨(p.1 - Real.sqrt 3) / 2, p.2⟩
    have hwre : w.re = (p.1 - Real.sqrt 3) / 2 := rfl
    have hwim : w.im = p.2 := rfl
    have hnormSq : Complex.normSq w = 1 := by
      rw [Complex.normSq_apply]
      dsimp [w]
      have hs := sqrt3_sq
      nlinarith
    have hnorm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        exact hnormSq
      have h := congrArg Real.sqrt hsq
      simpa [Real.sqrt_sq (norm_nonneg w)] using h
    have hw_circle : circleMap 0 1 w.arg = w := by
      have h := circleMap_zero_norm_arg w
      rwa [hnorm] at h
    have hwre_arg : w.re = Real.cos w.arg := by
      have h1 : (circleMap 0 1 w.arg).re = w.re := by rw [hw_circle]
      rw [← h1, circleMap_zero_re, one_mul]
    have hwim_arg : w.im = Real.sin w.arg := by
      have h1 : (circleMap 0 1 w.arg).im = w.im := by rw [hw_circle]
      rw [← h1, circleMap_zero_im, one_mul]
    have hπ : 0 < Real.pi := Real.pi_pos
    by_cases hnonneg : 0 ≤ w.arg
    · let θ : ℝ := w.arg
      have hθ : θ ∈ Set.Ico 0 (2 * Real.pi) := by
        rw [Set.mem_Ico]
        exact ⟨hnonneg, by linarith [Complex.arg_le_pi w, hπ]⟩
      have hcos : Real.cos θ = (p.1 - Real.sqrt 3) / 2 := by
        dsimp [θ]
        rw [← hwre_arg, hwre]
      have hsin : Real.sin θ = p.2 := by
        dsimp [θ]
        rw [← hwim_arg, hwim]
      refine ⟨θ, hθ, ?_⟩
      apply Prod.ext
      · dsimp [ellipseCurve7]
        linarith
      · dsimp [ellipseCurve7]
        exact hsin
    · have hneg : w.arg < 0 := lt_of_not_ge hnonneg
      let θ : ℝ := w.arg + 2 * Real.pi
      have hθ : θ ∈ Set.Ico 0 (2 * Real.pi) := by
        rw [Set.mem_Ico]
        constructor
        · dsimp [θ]
          linarith [Complex.neg_pi_lt_arg w]
        · dsimp [θ]
          linarith
      have hcos : Real.cos θ = (p.1 - Real.sqrt 3) / 2 := by
        dsimp [θ]
        rw [Real.cos_add_two_pi, ← hwre_arg, hwre]
      have hsin : Real.sin θ = p.2 := by
        dsimp [θ]
        rw [Real.sin_add_two_pi, ← hwim_arg, hwim]
      refine ⟨θ, hθ, ?_⟩
      apply Prod.ext
      · dsimp [ellipseCurve7]
        linarith
      · dsimp [ellipseCurve7]
        exact hsin


end

end awesome_exams.ma102a.final.y2022_spring.p7
