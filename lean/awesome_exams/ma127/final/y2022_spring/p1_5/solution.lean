module

public import awesome_exams.ma127.final.y2022_spring.p1_5.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p1_5

open MeasureTheory Filter Set
open scoped Topology

public section

private noncomputable def g5 (x : ℝ) : ℝ := Real.cos x / x

private noncomputable def F5 (x y : ℝ) : ℝ := if y ≤ x then g5 x else 0

private lemma F5_measurable : Measurable F5.uncurry := by
  unfold F5 g5
  change Measurable fun p : ℝ × ℝ => if p.2 ≤ p.1 then Real.cos p.1 / p.1 else 0
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    ((Real.continuous_cos.measurable.comp measurable_fst).div measurable_fst)
    measurable_const

private lemma inner_eq_indicator (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, F5 x y) = ∫ x in y..1, g5 x := by
  have hmem : (1 - y) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h1 : (fun x : ℝ => F5 x y) = (Set.Ici y).indicator g5 := by
    funext x
    by_cases hx : y ≤ x
    · simp [F5, hx, Set.indicator]
    · simp [F5, hx, Set.indicator]
  rw [h1]
  have hcomp : (∫ x in (0 : ℝ)..1, (fun x : ℝ => (Set.Ici y).indicator g5 (1 - x)) x) =
      ∫ x in ((1 : ℝ) - 1)..(1 - 0), (Set.Ici y).indicator g5 x :=
    intervalIntegral.integral_comp_sub_left (fun x => (Set.Ici y).indicator g5 x) 1
  have hcomp' : (∫ x in (0 : ℝ)..1, (fun x : ℝ => (Set.Ici y).indicator g5 (1 - x)) x) =
      ∫ x in (0 : ℝ)..1, (Set.Ici y).indicator g5 x := by
    simp
  have hfun2 : (fun x : ℝ => (Set.Ici y).indicator g5 (1 - x)) =
      ({x : ℝ | x ≤ 1 - y}).indicator (fun x : ℝ => g5 (1 - x)) := by
    funext x
    by_cases hx : x ≤ 1 - y
    · have hyx : y ≤ 1 - x := by linarith
      simp [Set.indicator, hx, hyx]
    · have hyx : ¬ y ≤ 1 - x := by linarith
      simp [Set.indicator, hx, hyx]
  calc
    (∫ x in (0 : ℝ)..1, (Set.Ici y).indicator g5 x)
        = ∫ x in (0 : ℝ)..1, (fun x : ℝ => (Set.Ici y).indicator g5 (1 - x)) x := by
          exact hcomp'.symm
    _ = ∫ x in (0 : ℝ)..1,
          ({x : ℝ | x ≤ 1 - y}).indicator (fun x : ℝ => g5 (1 - x)) x := by
          rw [hfun2]
    _ = ∫ x in (0 : ℝ)..(1 - y), (fun x : ℝ => g5 (1 - x)) x := by
          rw [intervalIntegral.integral_indicator hmem]
    _ = ∫ x in y..1, g5 x := by
          rw [intervalIntegral.integral_comp_sub_left (fun x => g5 x) 1]
          norm_num

private lemma F5_inner_abs (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, ‖F5 x y‖) = x * |g5 x| := by
  have hfun : (fun y : ℝ => ‖F5 x y‖) =
      ({y : ℝ | y ≤ x}).indicator (fun _ : ℝ => |g5 x|) := by
    funext y
    by_cases hy : y ≤ x
    · simp [F5, hy, Set.indicator, Real.norm_eq_abs]
    · simp [F5, hy, Set.indicator]
  rw [hfun]
  have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  rw [intervalIntegral.integral_indicator hxmem]
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul]

private lemma F5_integrableOn :
    IntegrableOn F5.uncurry (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := by
    dsimp [μ]
    exact Real.isFiniteMeasure_restrict_Ioc 0 1
  have hmeas : AEStronglyMeasurable F5.uncurry (μ.prod μ) :=
    F5_measurable.aestronglyMeasurable
  refine (MeasureTheory.integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hxI
    have hmeasY : AEStronglyMeasurable (fun y : ℝ => F5 x y) μ := by
      have hMy : Measurable (fun y : ℝ => F5 x y) := by
        unfold F5 g5
        exact Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const
      exact hMy.aestronglyMeasurable
    refine Integrable.of_bound hmeasY |g5 x| ?_
    filter_upwards with y
    unfold F5
    by_cases hy : y ≤ x
    · simp [hy]
    · simp [hy]
  · let g : ℝ × ℝ → ℝ := fun p => ‖F5 p.1 p.2‖
    have hg : AEStronglyMeasurable g (μ.prod μ) := by
      have : Measurable g := by
        dsimp [g]
        exact F5_measurable.norm
      exact this.aestronglyMeasurable
    have hOutMeas : AEStronglyMeasurable (fun x : ℝ => ∫ y : ℝ, ‖F5 x y‖ ∂μ) μ := by
      have h := hg.integral_prod_right' (μ := μ) (ν := μ)
      simpa only [g] using h
    refine Integrable.of_bound hOutMeas 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hxI
    change ‖∫ y : ℝ, ‖F5 x y‖ ∂μ‖ ≤ 1
    have hcomm : (∫ y : ℝ, ‖F5 x y‖ ∂μ) = ∫ y in (0 : ℝ)..1, ‖F5 x y‖ := by
      dsimp [μ]
      have h2 := intervalIntegral.intervalIntegral_eq_integral_uIoc
        (fun y : ℝ => ‖F5 x y‖) (0 : ℝ) 1 (volume : Measure ℝ)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h2
      simpa using h2.symm
    rw [hcomm, F5_inner_abs x hxI]
    have hval : x * |g5 x| = |Real.cos x| := by
      unfold g5
      rw [abs_div, abs_of_pos hxI.1]
      field_simp [hxI.1.ne']
    rw [hval, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact Real.abs_cos_le_one x

private lemma F5_swap_integrable :
    IntegrableOn (fun p : ℝ × ℝ => F5.uncurry p.swap)
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
  have hbase : Integrable F5.uncurry
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
        (volume.restrict (Set.uIoc (0 : ℝ) 1))) := by
    have h := F5_integrableOn.integrable
    rw [Measure.volume_eq_prod ℝ ℝ] at h
    rwa [← Measure.prod_restrict] at h
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  simpa [Function.comp_def] using (integrable_swap_iff (μ := volume.restrict (Set.uIoc (0 : ℝ) 1))
    (ν := volume.restrict (Set.uIoc (0 : ℝ) 1)) (f := F5.uncurry)).mpr hbase

private lemma inner_y_eq_cos (x : ℝ) (hx : x ∈ Set.uIoc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, F5 x y) = Real.cos x := by
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hxpos : 0 < x := hx.1
  have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hid : (fun y : ℝ => F5 x y) =
      ({y : ℝ | y ≤ x}).indicator (fun _ : ℝ => g5 x) := by
    funext y
    by_cases hy : y ≤ x
    · simp [F5, hy, Set.indicator]
    · simp [F5, hy, Set.indicator]
  rw [hid, intervalIntegral.integral_indicator hxmem, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  unfold g5
  field_simp [hxpos.ne']

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt iterated5
  have hstep1 : (∫ y in (0 : ℝ)..1, ∫ x in y..1, Real.cos x / x) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F5 x y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    exact (inner_eq_indicator y hy).symm
  rw [hstep1]
  have hswap := intervalIntegral_intervalIntegral_swap
    (F := fun y x : ℝ => F5 x y) F5_swap_integrable
  rw [hswap]
  have hin : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F5 x y) =
      ∫ x in (0 : ℝ)..1, Real.cos x := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    exact inner_y_eq_cos x hx
  rw [hin]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Real.sin (Real.cos x) x :=
    fun x _ => Real.hasDerivAt_sin x
  have hint : IntervalIntegrable Real.cos volume (0 : ℝ) 1 :=
    Real.continuous_cos.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

end

end awesome_exams.ma127.final.y2022_spring.p1_5
