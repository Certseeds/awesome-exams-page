module

public import awesome_exams.ma117.midterm.y2019_fall.p2_5.statement
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p2_5

open MeasureTheory

public section

/-- 第 2-5 题证明：矩形下界与弦上梯形上界给出 `N < M < P`。 -/
theorem p2_5 : p2_5_stmt := by
  intro f a b hab hf hf' hf''
  have hintf : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable (a := a) (b := b)
    rwa [Set.uIcc_of_le hab.le]
  have hmono : StrictMonoOn f (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hf (by rw [interior_Icc]; exact hf')
  have hsc : StrictConvexOn ℝ (Set.Icc a b) f := by
    apply strictConvexOn_of_deriv2_pos (convex_Icc a b) hf
    rw [interior_Icc]
    exact hf''
  constructor
  · have hgc : ContinuousOn (fun x => f x - f a) (Set.Icc a b) := hf.sub continuousOn_const
    have hpos : (0 : ℝ) < ∫ x in a..b, (f x - f a) := by
      apply intervalIntegral.integral_pos hab hgc
      · intro x hx
        exact sub_nonneg.mpr (hmono.monotoneOn (Set.left_mem_Icc.mpr hab.le)
          ⟨hx.1.le, hx.2⟩ hx.1.le)
      · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hlt : f a < f ((a + b) / 2) :=
          hmono (Set.left_mem_Icc.mpr hab.le) (by constructor <;> linarith) (by linarith)
        linarith
    have hintc : IntervalIntegrable (fun _ : ℝ => f a) volume a b :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hintf hintc, intervalIntegral.integral_const] at hpos
    simp only [smul_eq_mul] at hpos
    linarith
  · set m : ℝ := (f b - f a) / (b - a) with hmdef
    let L : ℝ → ℝ := fun x => f a + m * (x - a)
    have hLc : ContinuousOn L (Set.Icc a b) := by
      dsimp [L]
      exact continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hLle : ∀ x ∈ Set.Ioc a b, 0 ≤ L x - f x := by
      intro x hx
      rcases lt_or_eq_of_le hx.2 with hxb | hxb
      · have hxoo : x ∈ Set.Ioo a b := ⟨hx.1, hxb⟩
        have hα : 0 < (b - x) / (b - a) := div_pos (sub_pos.mpr hxb) (sub_pos.mpr hab)
        have hβ : 0 < (x - a) / (b - a) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hab)
        have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
          field_simp
          ring
        have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
        have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab.le
        have hne : a ≠ b := ne_of_lt hab
        have hcv := hsc.2 ha hb hne hα hβ hsum
        simp only [smul_eq_mul] at hcv
        have harg : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
          field_simp
          ring
        rw [harg] at hcv
        have hLval : L x = (b - x) / (b - a) * f a + (x - a) / (b - a) * f b := by
          dsimp [L]
          rw [hmdef]
          field_simp
          ring
        rw [hLval]
        exact sub_nonneg.mpr hcv.le
      · rw [hxb]
        have hLval : L b = f b := by
          dsimp [L]
          rw [hmdef]
          field_simp
          ring
        rw [hLval, sub_self]
    have hLpos : ∃ c ∈ Set.Icc a b, 0 < L c - f c := by
      refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hxoo : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have hα : 0 < (b - (a + b) / 2) / (b - a) := div_pos (by linarith) (sub_pos.mpr hab)
      have hβ : 0 < ((a + b) / 2 - a) / (b - a) := div_pos (by linarith) (sub_pos.mpr hab)
      have hsum : (b - (a + b) / 2) / (b - a) + ((a + b) / 2 - a) / (b - a) = 1 := by
        field_simp
        ring
      have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
      have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab.le
      have hcv := hsc.2 ha hb (ne_of_lt hab) hα hβ hsum
      simp only [smul_eq_mul] at hcv
      have harg : (b - (a + b) / 2) / (b - a) * a + ((a + b) / 2 - a) / (b - a) * b =
          (a + b) / 2 := by
        field_simp
        ring
      rw [harg] at hcv
      have hLval : L ((a + b) / 2) =
          (b - (a + b) / 2) / (b - a) * f a + ((a + b) / 2 - a) / (b - a) * f b := by
        dsimp [L]
        rw [hmdef]
        field_simp
        ring
      rw [hLval]
      exact sub_pos.mpr hcv
    have hintL : IntervalIntegrable L volume a b := by
      apply ContinuousOn.intervalIntegrable (a := a) (b := b)
      rwa [Set.uIcc_of_le hab.le]
    have hintg : IntervalIntegrable (fun x => L x - f x) volume a b := hintL.sub hintf
    have hpos : (0 : ℝ) < ∫ x in a..b, (L x - f x) :=
      intervalIntegral.integral_pos hab (hLc.sub hf) hLle hLpos
    rw [intervalIntegral.integral_sub hintL hintf] at hpos
    let F : ℝ → ℝ := fun x => f a * (x - a) + (m / 2) * (x - a) ^ 2
    have hFderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (L x) x := by
      intro x _
      have hx1 : HasDerivAt (fun y : ℝ => y - a) 1 x := (hasDerivAt_id x).sub_const a
      have h1 := hx1.const_mul (f a)
      have h2 := (hx1.pow 2).const_mul (m / 2)
      have hadd := h1.add h2
      convert hadd using 1
      dsimp [L]
      ring
    have hFint := intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hintL
    have hFeval : F b - F a = ((f a + f b) / 2) * (b - a) := by
      dsimp [F]
      rw [hmdef]
      have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
      field_simp
      ring
    rw [hFint, hFeval] at hpos
    linarith

end

end awesome_exams.ma117.midterm.y2019_fall.p2_5
