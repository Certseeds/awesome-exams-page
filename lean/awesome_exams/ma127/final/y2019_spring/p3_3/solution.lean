module

public import awesome_exams.ma127.final.y2019_spring.p3_3.statement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p3_3

open MeasureTheory Filter Set
open scoped Topology

public section

private noncomputable def g33 (x : ℝ) : ℝ := Real.tan x / x

private noncomputable def F33 (x y : ℝ) : ℝ := if y ≤ x then g33 x else 0

private lemma measurable_tan : Measurable Real.tan := by
  have hfun : Real.tan = fun x : ℝ => Real.sin x / Real.cos x := by
    funext x
    exact Real.tan_eq_sin_div_cos x
  rw [hfun]
  measurability

private lemma F33_measurable : Measurable F33.uncurry := by
  unfold F33 g33
  change Measurable fun p : ℝ × ℝ => if p.2 ≤ p.1 then Real.tan p.1 / p.1 else 0
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    ((measurable_tan.comp measurable_fst).div measurable_fst)
    measurable_const

private lemma cos_pos_on_zero_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < Real.cos x := by
  have hxlt : x < Real.pi / 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith [hx.2]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hxlt⟩

private lemma inner_eq_indicator (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, F33 x y) = ∫ x in y..1, g33 x := by
  have hmem : (1 - y) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h1 : (fun x : ℝ => F33 x y) = (Set.Ici y).indicator g33 := by
    funext x
    by_cases hx : y ≤ x
    · simp [F33, hx, Set.indicator]
    · simp [F33, hx, Set.indicator]
  rw [h1]
  have hcomp : (∫ x in (0 : ℝ)..1, (fun x : ℝ => (Set.Ici y).indicator g33 (1 - x)) x) =
      ∫ x in ((1 : ℝ) - 1)..(1 - 0), (Set.Ici y).indicator g33 x :=
    intervalIntegral.integral_comp_sub_left (fun x => (Set.Ici y).indicator g33 x) 1
  have hcomp' : (∫ x in (0 : ℝ)..1, (fun x : ℝ => (Set.Ici y).indicator g33 (1 - x)) x) =
      ∫ x in (0 : ℝ)..1, (Set.Ici y).indicator g33 x := by
    simp
  have hfun2 : (fun x : ℝ => (Set.Ici y).indicator g33 (1 - x)) =
      ({x : ℝ | x ≤ 1 - y}).indicator (fun x : ℝ => g33 (1 - x)) := by
    funext x
    by_cases hx : x ≤ 1 - y
    · have hyx : y ≤ 1 - x := by linarith
      simp [Set.indicator, hx, hyx]
    · have hyx : ¬ y ≤ 1 - x := by linarith
      simp [Set.indicator, hx, hyx]
  calc
    (∫ x in (0 : ℝ)..1, (Set.Ici y).indicator g33 x)
        = ∫ x in (0 : ℝ)..1, (fun x : ℝ => (Set.Ici y).indicator g33 (1 - x)) x := by
          exact hcomp'.symm
    _ = ∫ x in (0 : ℝ)..1,
          ({x : ℝ | x ≤ 1 - y}).indicator (fun x : ℝ => g33 (1 - x)) x := by
          rw [hfun2]
    _ = ∫ x in (0 : ℝ)..(1 - y), (fun x : ℝ => g33 (1 - x)) x := by
          rw [intervalIntegral.integral_indicator hmem]
    _ = ∫ x in y..1, g33 x := by
          rw [intervalIntegral.integral_comp_sub_left (fun x => g33 x) 1]
          norm_num

private lemma F33_inner_abs (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, ‖F33 x y‖) = x * |g33 x| := by
  have hfun : (fun y : ℝ => ‖F33 x y‖) =
      ({y : ℝ | y ≤ x}).indicator (fun _ : ℝ => |g33 x|) := by
    funext y
    by_cases hy : y ≤ x
    · simp [F33, hy, Set.indicator, Real.norm_eq_abs]
    · simp [F33, hy, Set.indicator]
  rw [hfun]
  have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  rw [intervalIntegral.integral_indicator hxmem]
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul]

private lemma tan_continuousOn_Icc :
    ContinuousOn Real.tan (Set.Icc (0 : ℝ) 1) := by
  refine Real.continuousOn_tan.mono ?_
  intro x hx
  exact (cos_pos_on_zero_one hx).ne'

private lemma F33_integrableOn :
    IntegrableOn F33.uncurry (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := by
    dsimp [μ]
    exact Real.isFiniteMeasure_restrict_Ioc 0 1
  have hmeas : AEStronglyMeasurable F33.uncurry (μ.prod μ) :=
    F33_measurable.aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    tan_continuousOn_Icc
  refine (MeasureTheory.integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hxI
    have hmeasY : AEStronglyMeasurable (fun y : ℝ => F33 x y) μ := by
      have hMy : Measurable (fun y : ℝ => F33 x y) := by
        unfold F33 g33
        exact Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const
      exact hMy.aestronglyMeasurable
    refine Integrable.of_bound hmeasY |g33 x| ?_
    filter_upwards with y
    unfold F33
    by_cases hy : y ≤ x
    · simp [hy]
    · simp [hy]
  · let g : ℝ × ℝ → ℝ := fun p => ‖F33 p.1 p.2‖
    have hg : AEStronglyMeasurable g (μ.prod μ) := by
      have : Measurable g := by
        dsimp [g]
        exact F33_measurable.norm
      exact this.aestronglyMeasurable
    have hOutMeas : AEStronglyMeasurable (fun x : ℝ => ∫ y : ℝ, ‖F33 x y‖ ∂μ) μ := by
      have h := hg.integral_prod_right' (μ := μ) (ν := μ)
      simpa only [g] using h
    refine Integrable.of_bound hOutMeas C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hxI
    have hcomm : (∫ y : ℝ, ‖F33 x y‖ ∂μ) = ∫ y in (0 : ℝ)..1, ‖F33 x y‖ := by
      dsimp [μ]
      have h2 := intervalIntegral.intervalIntegral_eq_integral_uIoc
        (fun y : ℝ => ‖F33 x y‖) (0 : ℝ) 1 (volume : Measure ℝ)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h2
      simpa using h2.symm
    change ‖∫ y : ℝ, ‖F33 x y‖ ∂μ‖ ≤ C
    rw [hcomm, F33_inner_abs x hxI]
    have hval : x * |g33 x| = |Real.tan x| := by
      unfold g33
      rw [abs_div, abs_of_pos hxI.1]
      field_simp [hxI.1.ne']
    rw [hval, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    simpa [Real.norm_eq_abs] using hC x ⟨hxI.1.le, hxI.2⟩

private lemma F33_swap_integrable :
    IntegrableOn (fun p : ℝ × ℝ => F33.uncurry p.swap)
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
  have hbase : Integrable F33.uncurry
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
        (volume.restrict (Set.uIoc (0 : ℝ) 1))) := by
    have h := F33_integrableOn.integrable
    rw [Measure.volume_eq_prod ℝ ℝ] at h
    rwa [← Measure.prod_restrict] at h
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  simpa [Function.comp_def] using (integrable_swap_iff (μ := volume.restrict (Set.uIoc (0 : ℝ) 1))
    (ν := volume.restrict (Set.uIoc (0 : ℝ) 1)) (f := F33.uncurry)).mpr hbase

private lemma inner_y_eq_tan (x : ℝ) (hx : x ∈ Set.uIoc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, F33 x y) = Real.tan x := by
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hxpos : 0 < x := hx.1
  have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hid : (fun y : ℝ => F33 x y) =
      ({y : ℝ | y ≤ x}).indicator (fun _ : ℝ => g33 x) := by
    funext y
    by_cases hy : y ≤ x
    · simp [F33, hy, Set.indicator]
    · simp [F33, hy, Set.indicator]
  rw [hid, intervalIntegral.integral_indicator hxmem, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  unfold g33
  field_simp [hxpos.ne']

theorem p3_3 : p3_3_stmt := by
  unfold p3_3_stmt
  have hstep1 : (∫ y in (0 : ℝ)..1, ∫ x in y..1, Real.tan x / x) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F33 x y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    exact (inner_eq_indicator y hy).symm
  rw [hstep1]
  have hswap := intervalIntegral_intervalIntegral_swap
    (F := fun y x : ℝ => F33 x y) F33_swap_integrable
  rw [hswap]
  have hin : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F33 x y) =
      ∫ x in (0 : ℝ)..1, Real.tan x := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    exact inner_y_eq_tan x hx
  rw [hin]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ => -Real.log (Real.cos z)) (Real.tan x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hxlt : x < Real.pi / 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith [hx.2]
    have hcosne : Real.cos x ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hxlt⟩).ne'
    have hlog : HasDerivAt (fun z : ℝ => Real.log (Real.cos z))
        ((-Real.sin x) / Real.cos x) x :=
      (Real.hasDerivAt_cos x).log hcosne
    have hneg := hlog.neg
    convert hneg using 1
    rw [Real.tan_eq_sin_div_cos]
    ring
  have hint : IntervalIntegrable Real.tan volume (0 : ℝ) 1 := by
    have hcont : ContinuousOn Real.tan (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact tan_continuousOn_Icc
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hcos1pos : 0 < Real.cos 1 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_zero, Real.log_one]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hcos1pos.ne']
  rw [Real.log_one]
  ring

end

end awesome_exams.ma127.final.y2019_spring.p3_3
