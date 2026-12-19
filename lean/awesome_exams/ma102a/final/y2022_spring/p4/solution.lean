module

public import awesome_exams.ma102a.final.y2022_spring.p4.statement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2022_spring.p4

open MeasureTheory Filter Set
open scoped Topology Interval

public section

/-! # 第 4 题解答 -/

private lemma diamond_closed : IsClosed diamond := by
  unfold diamond
  have hcont : Continuous fun p : ℝ × ℝ => |p.1| + |p.2| :=
    (continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd)
  exact isClosed_le hcont continuous_const

private lemma diamond_sub_cube : diamond ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  intro p hp
  simp only [diamond, mem_ofPred_eq, mem_prod, mem_Icc] at hp ⊢
  constructor
  · constructor <;> linarith [abs_nonneg p.1, abs_nonneg p.2, le_abs_self p.1,
      neg_abs_le p.1, le_abs_self p.2, neg_abs_le p.2]
  · constructor <;> linarith [abs_nonneg p.1, abs_nonneg p.2, le_abs_self p.1,
      neg_abs_le p.1, le_abs_self p.2, neg_abs_le p.2]

private lemma integrand4_cont : Continuous integrand4 := by
  unfold integrand4
  fun_prop

private lemma step1 : (∫ p in diamond, integrand4 p) =
    ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
      diamond.indicator integrand4 p := by
  have hDmeas : MeasurableSet diamond := diamond_closed.measurableSet
  rw [setIntegral_indicator hDmeas]
  have hinter : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ∩ diamond = diamond := by
    ext p
    constructor
    · intro hp; exact hp.2
    · intro hp; exact ⟨diamond_sub_cube hp, hp⟩
  rw [hinter]

private lemma integrable_cube : IntegrableOn integrand4
    (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  exact ContinuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
    hK integrand4_cont.continuousOn

private lemma inner_integral (x h : ℝ) :
    (∫ y in (-h)..h, integrand4 (x, y)) = x ^ 2 * (2 * h ^ 3 / 3) := by
  have hfun : (fun y : ℝ => integrand4 (x, y)) =
      fun y : ℝ => x ^ 2 * y ^ 2 + x * y := by
    ext y
    simp [integrand4]
  rw [hfun]
  have h1 : IntervalIntegrable (fun y : ℝ => x ^ 2 * y ^ 2) volume (-h) h :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun y : ℝ => x * y) volume (-h) h :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_pow 2, integral_id]
  ring

private lemma inner_over_Icc (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (∫ y in Set.Icc (-1 : ℝ) 1, diamond.indicator integrand4 (x, y)) =
      ∫ y in (-(1 - |x|))..(1 - |x|), integrand4 (x, y) := by
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
  have hh0 : 0 ≤ 1 - |x| := by linarith
  have hhle : 1 - |x| ≤ 1 := by linarith [abs_nonneg x]
  have hfun_eq : (fun y : ℝ => diamond.indicator integrand4 (x, y)) =
      (Set.Icc (-(1 - |x|)) (1 - |x|)).indicator
        (fun y : ℝ => integrand4 (x, y)) := by
    ext y
    by_cases hy : |y| ≤ 1 - |x|
    · have hmem : (x, y) ∈ diamond := by
        simp only [diamond, mem_ofPred_eq]
        linarith [abs_nonneg x, abs_nonneg y]
      have hyI : y ∈ Set.Icc (-(1 - |x|)) (1 - |x|) := by
        exact abs_le.mp hy
      have hlhs : diamond.indicator integrand4 (x, y) = integrand4 (x, y) := by
        rw [Set.indicator, ite_eq_left hmem]
      have hrhs : (Set.Icc (-(1 - |x|)) (1 - |x|)).indicator
          (fun y : ℝ => integrand4 (x, y)) y = integrand4 (x, y) := by
        rw [Set.indicator, ite_eq_left hyI]
      rw [hlhs, hrhs]
    · have hmem : (x, y) ∉ diamond := by
        intro hd
        have hd' : |x| + |y| ≤ 1 := hd
        apply hy
        linarith [abs_nonneg x, abs_nonneg y]
      have hyI : y ∉ Set.Icc (-(1 - |x|)) (1 - |x|) := by
        intro hyI
        apply hy
        exact abs_le.mpr hyI
      have hlhs : diamond.indicator integrand4 (x, y) = 0 := by
        rw [Set.indicator, ite_eq_right hmem]
      have hrhs : (Set.Icc (-(1 - |x|)) (1 - |x|)).indicator
          (fun y : ℝ => integrand4 (x, y)) y = 0 := by
        rw [Set.indicator, ite_eq_right hyI]
      rw [hlhs, hrhs]
  rw [hfun_eq]
  rw [setIntegral_indicator measurableSet_Icc]
  have hinter : Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (-(1 - |x|)) (1 - |x|) =
      Set.Icc (-(1 - |x|)) (1 - |x|) := by
    apply Set.inter_eq_right.mpr
    intro y hy
    constructor <;> linarith [hy.1, hy.2, hh0, hhle]
  rw [hinter]
  rw [intervalIntegral.integral_of_le (by linarith : -(1 - |x|) ≤ 1 - |x|)]
  rw [integral_Icc_eq_integral_Ioc]

private lemma integrable_poly01 (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ n) volume (0 : ℝ) 1 :=
  (continuous_pow n).intervalIntegrable _ _

private lemma poly_integral01 :
    (∫ x in (0 : ℝ)..1, x ^ 2 - 3 * x ^ 3 + 3 * x ^ 4 - x ^ 5) = 1 / 60 := by
  have h2 := integrable_poly01 2
  have h3 := integrable_poly01 3
  have h4 := integrable_poly01 4
  have h5 := integrable_poly01 5
  have h23 : IntervalIntegrable (fun x : ℝ => x ^ 2 - 3 * x ^ 3) volume (0 : ℝ) 1 :=
    h2.sub (h3.const_mul 3)
  have h23_4 : IntervalIntegrable (fun x : ℝ => x ^ 2 - 3 * x ^ 3 + 3 * x ^ 4)
      volume (0 : ℝ) 1 :=
    h23.add (h4.const_mul 3)
  rw [intervalIntegral.integral_sub h23_4 h5]
  rw [intervalIntegral.integral_add h23 (h4.const_mul 3)]
  rw [intervalIntegral.integral_sub h2 (h3.const_mul 3)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_pow, integral_pow, integral_pow, integral_pow]
  norm_num

private lemma nonneg_poly_integral :
    (∫ x in (0 : ℝ)..1, x ^ 2 * (2 * (1 - x) ^ 3 / 3)) = 1 / 90 := by
  have hfun : (fun x : ℝ => x ^ 2 * (2 * (1 - x) ^ 3 / 3)) =
      fun x : ℝ => (2 / 3 : ℝ) * (x ^ 2 - 3 * x ^ 3 + 3 * x ^ 4 - x ^ 5) := by
    ext x
    ring
  rw [hfun, intervalIntegral.integral_const_mul, poly_integral01]
  norm_num

private lemma outer_integral :
    (∫ x in Set.Icc (-1 : ℝ) 1, x ^ 2 * (2 * (1 - |x|) ^ 3 / 3)) = 1 / 45 := by
  let G : ℝ → ℝ := fun x => x ^ 2 * (2 * (1 - |x|) ^ 3 / 3)
  have hGcont : Continuous G := by
    dsimp [G]
    fun_prop
  have hIcc : (∫ x in Set.Icc (-1 : ℝ) 1, G x) = ∫ x in (-1 : ℝ)..1, G x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [integral_Icc_eq_integral_Ioc]
  change (∫ x in Set.Icc (-1 : ℝ) 1, G x) = 1 / 45
  rw [hIcc]
  have hsplit : (∫ x in (-1 : ℝ)..1, G x) =
      (∫ x in (-1 : ℝ)..0, G x) + ∫ x in (0 : ℝ)..1, G x := by
    have h1 : IntervalIntegrable G volume (-1 : ℝ) 0 := hGcont.intervalIntegrable (-1) 0
    have h2 : IntervalIntegrable G volume (0 : ℝ) 1 := hGcont.intervalIntegrable 0 1
    exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume) h1 h2).symm
  rw [hsplit]
  have hleft : (∫ x in (-1 : ℝ)..0, G x) = 1 / 90 := by
    let f : ℝ → ℝ := fun x => x ^ 2 * (2 * (1 - x) ^ 3 / 3)
    have hcongr : (∫ x in (-1 : ℝ)..0, G x) = ∫ x in (-1 : ℝ)..0, f (-x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hxle : x ≤ 0 := by
        rcases Set.mem_uIcc.mp hx with h | h <;> linarith
      dsimp [G, f]
      rw [abs_of_nonpos hxle]
      ring
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0) (f := f)
    have hcomp' : (∫ x in (-1 : ℝ)..0, f (-x)) = ∫ x in (0 : ℝ)..1, f x := by
      simpa only [neg_zero, neg_neg] using hcomp
    rw [hcongr, hcomp']
    exact nonneg_poly_integral
  have hright : (∫ x in (0 : ℝ)..1, G x) = 1 / 90 := by
    have hcongr : (∫ x in (0 : ℝ)..1, G x) =
        ∫ x in (0 : ℝ)..1, x ^ 2 * (2 * (1 - x) ^ 3 / 3) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx0 : 0 ≤ x := by
        rcases Set.mem_uIcc.mp hx with h | h <;> linarith
      simp only [G, abs_of_nonneg hx0]
    rw [hcongr]
    exact nonneg_poly_integral
  rw [hleft, hright]
  norm_num

lemma p4_proof : p4_stmt := by
  change I4 = 1 / 45
  unfold I4
  rw [step1]
  have hDmeas : MeasurableSet diamond := diamond_closed.measurableSet
  have hIntInd : IntegrableOn (fun p : ℝ × ℝ => diamond.indicator integrand4 p)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    integrable_cube.indicator hDmeas
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from
    Measure.volume_eq_prod ℝ ℝ]
  rw [setIntegral_prod (fun p : ℝ × ℝ => diamond.indicator integrand4 p) hIntInd]
  have hstep2 : (∫ x in Set.Icc (-1 : ℝ) 1,
      ∫ y in Set.Icc (-1 : ℝ) 1, diamond.indicator integrand4 (x, y)) =
      ∫ x in Set.Icc (-1 : ℝ) 1,
        (∫ y in (-(1 - |x|))..(1 - |x|), integrand4 (x, y)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact inner_over_Icc x hx
  rw [hstep2]
  have hstep3 : (∫ x in Set.Icc (-1 : ℝ) 1,
        (∫ y in (-(1 - |x|))..(1 - |x|), integrand4 (x, y))) =
      ∫ x in Set.Icc (-1 : ℝ) 1, x ^ 2 * (2 * (1 - |x|) ^ 3 / 3) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact inner_integral x (1 - |x|)
  rw [hstep3]
  exact outer_integral


theorem p4 : p4_stmt := p4_proof

end

end awesome_exams.ma102a.final.y2022_spring.p4
