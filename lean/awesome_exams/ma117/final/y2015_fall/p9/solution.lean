module

public import awesome_exams.ma117.final.y2015_fall.p9.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p9

open MeasureTheory

public section

private lemma integral_abs_shift_le_two {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    (∫ t in (0 : ℝ)..2, |x - t|) ≤ 2 := by
  let L : ℝ → ℝ := fun t => x + (1 - x) * t
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 2, |x - t| ≤ L t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht2 : t ≤ 2 := ht.2
    by_cases htx : t ≤ x
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - t)]
      have hprod : 0 ≤ t * (2 - x) := mul_nonneg ht0 (by linarith [hx.2])
      dsimp [L]
      nlinarith
    · have hxt : x ≤ t := le_of_not_ge htx
      rw [abs_of_nonpos (by linarith : x - t ≤ 0)]
      have hprod : 0 ≤ x * (2 - t) := mul_nonneg hx.1 (by linarith)
      dsimp [L]
      nlinarith
  have hint_abs : IntervalIntegrable (fun t : ℝ => |x - t|) volume (0 : ℝ) 2 :=
    (continuous_abs.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 2
  have hint_L : IntervalIntegrable L volume (0 : ℝ) 2 :=
    ((continuous_const.add (continuous_const.mul continuous_id)) :
      Continuous L).intervalIntegrable 0 2
  have hmono := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 2 by norm_num)
    hint_abs hint_L hbound
  have hLval : (∫ t in (0 : ℝ)..2, L t) = 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ => x) volume (0 : ℝ) 2 :=
      continuous_const.intervalIntegrable 0 2
    have h2 : IntervalIntegrable (fun t : ℝ => (1 - x) * t) volume (0 : ℝ) 2 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 2
    dsimp [L]
    rw [intervalIntegral.integral_add h1 h2]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  linarith

private lemma abs_sub_le_of_derivWithin_le {g : ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 2))
    (hg' : ∀ y ∈ Set.Icc (0 : ℝ) 2, |derivWithin g (Set.Icc (0 : ℝ) 2) y| ≤ 1)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 2) (hb : b ∈ Set.Icc (0 : ℝ) 2) (hab : a < b) :
    |g b - g a| ≤ b - a := by
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 2 := fun y hy =>
    ⟨le_trans ha.1 hy.1, le_trans hy.2 hb.2⟩
  have hcont : ContinuousOn g (Set.Icc a b) := hg.continuousOn.mono hsub
  have hderiv : ∀ y ∈ Set.Ioo a b,
      HasDerivAt g (derivWithin g (Set.Icc (0 : ℝ) 2) y) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_le_of_lt ha.1 hy.1
    have hy2 : y < 2 := lt_of_lt_of_le hy.2 hb.2
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hy0, le_of_lt hy2⟩
    exact (hg y hyIcc).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy0 hy2)
  rcases exists_hasDerivAt_eq_slope g (derivWithin g (Set.Icc (0 : ℝ) 2)) hab hcont hderiv with
    ⟨c, hc, hslope⟩
  have hcIcc : c ∈ Set.Icc (0 : ℝ) 2 := hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : g b - g a = derivWithin g (Set.Icc (0 : ℝ) 2) c * (b - a) := by
    rw [hslope]
    field_simp [ne_of_gt hba]
  rw [hdiff, abs_mul, abs_of_pos hba]
  nlinarith [hg' c hcIcc]

theorem p9 : p9_stmt := by
  intro f hf x hx
  rcases hf with ⟨hdiff_f, hdiff_f', hfb, hf''⟩
  let g : ℝ → ℝ := derivWithin f (Set.Icc (0 : ℝ) 2)
  have hcont_f : ContinuousOn f (Set.Icc (0 : ℝ) 2) := hdiff_f.continuousOn
  have hcont_g : ContinuousOn g (Set.Icc (0 : ℝ) 2) := hdiff_f'.continuousOn
  have hderiv_f_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt f (g y) y := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    exact (hdiff_f y hyIcc).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hlip : ∀ t ∈ Set.Icc (0 : ℝ) 2, |g t - g x| ≤ |t - x| := by
    intro t ht
    rcases lt_trichotomy x t with hlt | rfl | hgt
    · rw [abs_of_pos (sub_pos.mpr hlt)]
      exact abs_sub_le_of_derivWithin_le hdiff_f' hf'' hx ht hlt
    · simp
    · rw [abs_sub_comm (g t) (g x), abs_sub_comm t x, abs_of_pos (sub_pos.mpr hgt)]
      exact abs_sub_le_of_derivWithin_le hdiff_f' hf'' ht hx hgt
  have hint_deriv : IntervalIntegrable g volume (0 : ℝ) 2 :=
    hcont_g.intervalIntegrable_of_Icc (by norm_num)
  have hFTC : (∫ t in (0 : ℝ)..2, g t) = f 2 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont_f
      hderiv_f_Ioo hint_deriv
  have hint_const : IntervalIntegrable (fun _ : ℝ => g x) volume (0 : ℝ) 2 :=
    continuous_const.intervalIntegrable 0 2
  have hconst_int : (∫ t in (0 : ℝ)..2, g x) = 2 * g x := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hsplit :
      (∫ t in (0 : ℝ)..2, (g x - g t))
        = (∫ t in (0 : ℝ)..2, g x) - (∫ t in (0 : ℝ)..2, g t) :=
    intervalIntegral.integral_sub hint_const hint_deriv
  have hEqsub : 2 * g x - (f 2 - f 0) =
      (∫ t in (0 : ℝ)..2, (g x - g t)) := by
    rw [hsplit, hconst_int, hFTC]
  have hEq : 2 * g x =
      (f 2 - f 0) + (∫ t in (0 : ℝ)..2, (g x - g t)) := by
    linarith
  have hf2b : |f 2| ≤ 1 := hfb 2 (by norm_num)
  have hf0b : |f 0| ≤ 1 := hfb 0 (by norm_num)
  have hfdiff : |f 2 - f 0| ≤ 2 := by
    have h := abs_sub (f 2) (f 0)
    linarith
  have hint_abs1 : IntervalIntegrable (fun t : ℝ => |g x - g t|)
      volume (0 : ℝ) 2 :=
    (continuous_abs.comp_continuousOn (continuousOn_const.sub hcont_g)).intervalIntegrable_of_Icc
      (by norm_num)
  have hint_abs2 : IntervalIntegrable (fun t : ℝ => |x - t|) volume (0 : ℝ) 2 :=
    (continuous_abs.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 2
  have hmono : (∫ t in (0 : ℝ)..2, |g x - g t|) ≤
      (∫ t in (0 : ℝ)..2, |x - t|) := by
    refine intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 2 by norm_num)
      hint_abs1 hint_abs2 ?_
    intro t ht
    have hl := hlip t ht
    rw [abs_sub_comm (g x) (g t), abs_sub_comm x t]
    exact hl
  have key : 2 * |g x| ≤
      2 + (∫ t in (0 : ℝ)..2, |x - t|) := by
    calc
      2 * |g x| = |2 * g x| := by
        rw [abs_mul]
        norm_num
      _ = |(f 2 - f 0) + (∫ t in (0 : ℝ)..2, (g x - g t))| := by
        rw [hEq]
      _ ≤ |f 2 - f 0| + |(∫ t in (0 : ℝ)..2, (g x - g t))| :=
        abs_add_le _ _
      _ ≤ 2 + (∫ t in (0 : ℝ)..2, |g x - g t|) := by
        have hJ := intervalIntegral.abs_integral_le_integral_abs
          (f := fun t : ℝ => g x - g t) (a := (0 : ℝ)) (b := 2)
          (μ := volume) (show (0 : ℝ) ≤ 2 by norm_num)
        linarith
      _ ≤ 2 + (∫ t in (0 : ℝ)..2, |x - t|) := by linarith
  have hshift := integral_abs_shift_le_two hx
  have hfinal : 2 * |g x| ≤ 4 := by linarith
  linarith

end

end awesome_exams.ma117.final.y2015_fall.p9
