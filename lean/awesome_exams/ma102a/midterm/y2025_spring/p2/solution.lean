module

public import awesome_exams.ma102a.midterm.y2025_spring.p2.statement

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p2

open MeasureTheory Metric Set Filter Topology

public section

private lemma curveY_deriv_pos (x : ℝ) (hx : 0 < x) :
    HasDerivAt curveY (-(3 / 2) * Real.sqrt x) x := by
  have hr := Real.hasDerivAt_rpow_const (x := x) (p := (3 / 2 : ℝ)) (Or.inl (ne_of_gt hx))
  rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num] at hr
  have hsub : HasDerivAt (fun u : ℝ => 1 - u ^ (3 / 2 : ℝ))
      (-(3 / 2) * x ^ (1 / 2 : ℝ)) x :=
    (hr.const_sub 1).congr_deriv (by ring)
  rw [Real.sqrt_eq_rpow]
  apply hsub.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
  unfold curveY
  rw [abs_of_pos hu]

private lemma curveY_deriv_neg (x : ℝ) (hx : x < 0) :
    HasDerivAt curveY ((3 / 2) * Real.sqrt (-x)) x := by
  have hneg : -x ≠ 0 := ne_of_gt (neg_pos.mpr hx)
  have hr := Real.hasDerivAt_rpow_const (x := -x) (p := (3 / 2 : ℝ)) (Or.inl hneg)
  rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num] at hr
  have hcomp := hr.comp x (hasDerivAt_neg x)
  have hsub : HasDerivAt (fun u : ℝ => 1 - (-u) ^ (3 / 2 : ℝ))
      ((3 / 2) * (-x) ^ (1 / 2 : ℝ)) x :=
    hcomp.const_sub 1 |>.congr_deriv (by ring)
  rw [Real.sqrt_eq_rpow]
  apply hsub.congr_of_eventuallyEq
  filter_upwards [isOpen_Iio.mem_nhds hx] with u hu
  unfold curveY
  rw [abs_of_neg hu]

private lemma curveY_hasDerivAt_zero : HasDerivAt curveY 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hnorm : ∀ t : ℝ, t ≠ 0 →
      ‖t⁻¹ • (curveY (0 + t) - curveY 0)‖ = |t| ^ (1 / 2 : ℝ) := by
    intro t ht
    have htabs : (0 : ℝ) < |t| := abs_pos.mpr ht
    have hval : curveY (0 + t) - curveY 0 = -(|t| ^ (3 / 2 : ℝ)) := by
      simp only [zero_add, curveY]
      ring
    rw [hval, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_inv, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |t| ^ (3 / 2 : ℝ)),
      ← div_eq_inv_mul]
    have hr := Real.rpow_sub htabs (3 / 2 : ℝ) 1
    rw [Real.rpow_one, show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num] at hr
    exact hr.symm
  have htend : Tendsto (fun t : ℝ => |t| ^ (1 / 2 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => |t| ^ (1 / 2 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp continuous_abs
    have h0 := hc.tendsto 0
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      h0.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ htend
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  exact le_of_eq (hnorm t ht0)

private lemma curveY_deriv_sq : ∀ x : ℝ, (deriv curveY x) ^ 2 = (9 / 4) * |x| := by
  intro x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hd := (curveY_deriv_neg x hx).deriv
    rw [hd, abs_of_neg hx]
    have hs := Real.sq_sqrt (le_of_lt (neg_pos.mpr hx))
    nlinarith [hs]
  · subst hx
    rw [(curveY_hasDerivAt_zero).deriv]
    simp
  · have hd := (curveY_deriv_pos x hx).deriv
    rw [hd, abs_of_pos hx]
    have hs := Real.sq_sqrt hx.le
    nlinarith [hs]

private lemma arc_prim_deriv (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (8 / 27) * (Real.sqrt (1 + (9 / 4) * u)) ^ 3)
      (Real.sqrt (1 + (9 / 4) * x)) x := by
  have hx' : (0 : ℝ) ≤ x := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact hx.1
  have hpos : (0 : ℝ) < 1 + (9 / 4) * x := by positivity
  have hs_pos : 0 < Real.sqrt (1 + (9 / 4) * x) := Real.sqrt_pos.mpr hpos
  have harg : HasDerivAt (fun u : ℝ => 1 + (9 / 4) * u) (9 / 4) x := by
    exact (((hasDerivAt_id' x).const_mul (9 / 4)).const_add 1).congr_deriv (by norm_num)
  have hF := ((harg.sqrt (ne_of_gt hpos)).pow 3).const_mul (8 / 27)
  refine hF.congr_deriv ?_
  have hs_ne : Real.sqrt (1 + (9 / 4) * x) ≠ 0 := ne_of_gt hs_pos
  field_simp
  ring

theorem p2_1 : p2_1_stmt := by
  change (∫ x in (-1 : ℝ)..1, Real.sqrt (1 + (deriv curveY x) ^ 2)) = _
  simp_rw [curveY_deriv_sq]
  set g : ℝ → ℝ := fun x => Real.sqrt (1 + (9 / 4) * |x|) with hg
  have hgcont : Continuous g := by
    rw [hg]
    fun_prop
  have h1 : ∫ x in (-1 : ℝ)..0, g x = ∫ x in (0 : ℝ)..1, g x := by
    have hneg := intervalIntegral.integral_comp_neg
      (f := g) (a := (-1 : ℝ)) (b := (0 : ℝ))
    have heq : (fun x => g (-x)) = g := by
      funext x
      simp [hg, abs_neg]
    rw [heq] at hneg
    simpa using hneg
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hgcont.intervalIntegrable (μ := volume) (-1) 0) (hgcont.intervalIntegrable (μ := volume) 0 1)
  have h2 : ∫ x in (0 : ℝ)..1, g x =
      ∫ x in (0 : ℝ)..1, Real.sqrt (1 + (9 / 4) * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    simp only [hg, abs_of_nonneg hx.1]
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt arc_prim_deriv
    (((Continuous.intervalIntegrable (by fun_prop) 0 1 (μ := volume))))
  rw [show (1 : ℝ) + (9 / 4) * 1 = (13 / 4 : ℝ) by norm_num] at hval
  have h13 : Real.sqrt (13 / 4) = Real.sqrt 13 / 2 := by
    have hsq : (13 / 4 : ℝ) = (Real.sqrt 13 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have h10 : (1 : ℝ) + (9 / 4) * 0 = 1 := by norm_num
  rw [h13, h10, Real.sqrt_one] at hval
  have hneg_eq : ∫ x in (-1 : ℝ)..0, g x = ∫ x in (0 : ℝ)..1,
      Real.sqrt (1 + (9 / 4) * x) := by rw [h1, h2]
  rw [← hadd, hneg_eq, h2, hval]
  have hcu : (Real.sqrt 13 / 2) ^ 3 = 13 * Real.sqrt 13 / 8 := by
    rw [div_pow, show Real.sqrt 13 ^ 3 = Real.sqrt 13 ^ 2 * Real.sqrt 13 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  rw [hcu]
  ring

private lemma lintegral_Ioc_ofReal' {a b : ℝ} (h : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le h]
  have hint : IntegrableOn f (Ioc a b) volume :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hnn x ⟨hx.1.le, hx.2⟩
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn').symm

private lemma disk_volume (R : ℝ) (hR : 0 ≤ R) :
    volume {xz : ℝ × ℝ | Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ R} =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hk : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 * 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod]
    simp
  have hdist : ∀ xz : ℝ × ℝ,
      dist (WithLp.toLp 2 xz : WithLp 2 (ℝ × ℝ)) 0 = Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) := by
    intro xz
    rw [dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    simp [WithLp.prod_norm_sq_eq_of_L2]
  have hpre : (WithLp.toLp 2 : (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) ⁻¹'
      (closedBall 0 R) = {xz : ℝ × ℝ | Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ R} := by
    ext xz
    simp only [Set.mem_preimage, mem_closedBall, hdist, Set.mem_ofPred_eq]
  have hvol : volume (closedBall (0 : WithLp 2 (ℝ × ℝ)) R) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [InnerProductSpace.volume_closedBall_of_dim_even hk, hk]
    simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [← ENNReal.ofReal_pow hR, ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [← hpre, (WithLp.volume_preserving_toLp ℝ ℝ).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, hvol]

private lemma curveY_nonneg_of_abs_le_one (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ curveY x := by
  have hr : |x| ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg x) hx (by norm_num)
  unfold curveY
  linarith

private lemma curveY_sq_half {x : ℝ} (hx : 0 ≤ x) :
    (curveY x) ^ 2 = 1 - 2 * x ^ (3 / 2 : ℝ) + x ^ 3 := by
  have hr : (x ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = x ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hx,
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  unfold curveY
  rw [abs_of_nonneg hx]
  have hsq : (1 - x ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
      1 - 2 * x ^ (3 / 2 : ℝ) + (x ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by ring
  rw [hsq, hr]

private lemma vol_prim_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ =>
        Real.pi * (u - (4 / 5) * u ^ (5 / 2 : ℝ) + u ^ 4 / 4))
      (Real.pi * (1 - 2 * x ^ (3 / 2 : ℝ) + x ^ 3)) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hr5 := Real.hasDerivAt_rpow_const (x := x) (p := (5 / 2 : ℝ)) (Or.inl hx0)
  rw [show (5 / 2 : ℝ) - 1 = (3 / 2 : ℝ) by norm_num] at hr5
  have h1 : HasDerivAt (fun u : ℝ => u ^ (5 / 2 : ℝ))
      ((5 / 2) * x ^ (3 / 2 : ℝ)) x := hr5
  have h2 := (hasDerivAt_id' x).sub (h1.const_mul (4 / 5))
  have h3 := (hasDerivAt_pow 4 x).div_const 4
  have hall := (h2.add h3).const_mul Real.pi
  exact hall.congr_deriv (by ring)

theorem p2_2 : p2_2_stmt := by
  change volume revolveBody = ENNReal.ofReal (9 * Real.pi / 10)
  have hmeas_reg : MeasurableSet region2 := by
    unfold region2 curveY
    measurability
  have hmeas : MeasurableSet revolveBody := by
    unfold revolveBody revolveX
    exact hmeas_reg.preimage (by fun_prop)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  let F : ℝ → ENNReal := (Ioc (-1 : ℝ) 1).indicator
    (fun x => ENNReal.ofReal (Real.pi * (curveY x) ^ 2))
  have hsec : ∀ᵐ x : ℝ, volume (Prod.mk x ⁻¹' revolveBody) = F x := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ -1 by rw [ae_iff]; simp,
      show ∀ᵐ x : ℝ, x ≠ 1 by rw [ae_iff]; simp] with x hxne1 hxne2
    have hpre_eq : Prod.mk x ⁻¹' revolveBody =
        {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region2} := rfl
    rw [hpre_eq]
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · have hR0 : 0 ≤ curveY x :=
        curveY_nonneg_of_abs_le_one x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
      have hset : {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region2} =
          {yz : ℝ × ℝ | Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ≤ curveY x} := by
        ext yz
        simp only [Set.mem_ofPred_eq, region2]
        have hr0 : 0 ≤ Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) := Real.sqrt_nonneg _
        constructor
        · rintro ⟨_, _, _, h4⟩
          exact h4
        · intro hR
          exact ⟨hx.1.le, hx.2.le, hr0, hR⟩
      rw [hset, disk_volume _ hR0]
      have hmem : x ∈ Ioc (-1 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
      simp only [F, Set.indicator_of_mem hmem]
    · have hxout : x < -1 ∨ 1 < x := by
        rcases lt_or_gt_of_ne hxne1 with h | h
        · exact Or.inl h
        · rcases lt_or_gt_of_ne hxne2 with h2 | h2
          · exact absurd (mem_Ioo.mpr ⟨h, h2⟩) hx
          · exact Or.inr h2
      have hempty : {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region2} =
          ∅ := by
        ext yz
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, region2]
        rintro ⟨h1, h2, _, _⟩
        rcases hxout with h | h <;> linarith
      rw [hempty, measure_empty]
      have hmem : x ∉ Ioc (-1 : ℝ) 1 := fun h => by
        rcases hxout with h' | h' <;> linarith [h.1, h.2]
      simp only [F, Set.indicator_of_notMem hmem]
  rw [lintegral_congr_ae hsec]
  rw [show (∫⁻ x, F x) = ∫⁻ x in Ioc (-1 : ℝ) 1,
      ENNReal.ofReal (Real.pi * (curveY x) ^ 2) from
    lintegral_indicator measurableSet_Ioc _]
  have hfc : Continuous (fun x : ℝ => Real.pi * (curveY x) ^ 2) := by
    unfold curveY
    fun_prop
  have hnn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ Real.pi * (curveY x) ^ 2 := by
    intro x hx
    positivity
  rw [lintegral_Ioc_ofReal' (by norm_num : (-1 : ℝ) ≤ 1) hfc hnn]
  have heven : ∫ x in (-1 : ℝ)..0, Real.pi * (curveY x) ^ 2 =
      ∫ x in (0 : ℝ)..1, Real.pi * (curveY x) ^ 2 := by
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => Real.pi * (curveY x) ^ 2) (a := (-1 : ℝ)) (b := (0 : ℝ))
    have heq : (fun x : ℝ => Real.pi * (curveY (-x)) ^ 2) =
        (fun x : ℝ => Real.pi * (curveY x) ^ 2) := by
      funext x
      unfold curveY
      rw [abs_neg]
    rw [heq] at hneg
    simpa using hneg
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hfc.intervalIntegrable (μ := volume) (-1) 0) (hfc.intervalIntegrable (μ := volume) 0 1)
  have hhalf : ∫ x in (0 : ℝ)..1, Real.pi * (curveY x) ^ 2 =
      ∫ x in (0 : ℝ)..1, Real.pi * (1 - 2 * x ^ (3 / 2 : ℝ) + x ^ 3) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp only
    rw [curveY_sq_half hx.1]
  have hcont : Continuous (fun x : ℝ =>
      Real.pi * (1 - 2 * x ^ (3 / 2 : ℝ) + x ^ 3)) := by
    fun_prop
  have hint : IntervalIntegrable _ volume 0 1 := hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun u : ℝ => Real.pi * (u - (4 / 5) * u ^ (5 / 2 : ℝ) + u ^ 4 / 4))
    (by fun_prop) (fun x hx => vol_prim_deriv hx) hint
  rw [← hadd, heven, hhalf, hftc]
  congr 1
  norm_num
  ring

set_option linter.dupNamespace false in
theorem p2 : p2_stmt := ⟨p2_1, p2_2⟩

end

end awesome_exams.ma102a.midterm.y2025_spring.p2
