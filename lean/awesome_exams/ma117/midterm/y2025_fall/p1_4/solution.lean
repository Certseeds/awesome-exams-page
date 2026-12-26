module

public import awesome_exams.ma117.midterm.y2025_fall.p1_4.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2025_fall.p1_4

open MeasureTheory

public section

private lemma hasDerivAt_chord_antideriv (a b fa fb x : ℝ) :
    HasDerivAt (fun y : ℝ => fa * y + ((fb - fa) / (b - a)) * (y - a) ^ 2 / 2)
      (fa + (x - a) * ((fb - fa) / (b - a))) x := by
  have hlin : HasDerivAt (fun y : ℝ => fa * y) fa x := by
    simpa using (hasDerivAt_id x).const_mul fa
  have hsub : HasDerivAt (fun y : ℝ => y - a) 1 x := by
    simpa using (hasDerivAt_id x).sub_const a
  have hsq := hsub.pow 2
  have hquad : HasDerivAt (fun y : ℝ => ((fb - fa) / (b - a)) * (y - a) ^ 2 / 2)
      (((fb - fa) / (b - a)) * (2 * (x - a)) / 2) x := by
    have h := hsq.const_mul ((fb - fa) / (b - a))
    convert h.div_const 2 using 1
    norm_num
  have h := hlin.add hquad
  convert h using 1
  ring

theorem p1_4 : p1_4_stmt := by
  intro f a b hab hcont hpos hderivneg hderiv2pos
  have hanti : StrictAntiOn f (Set.Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) hcont
    intro x hx
    rw [interior_Icc] at hx
    exact hderivneg x hx
  have hf_gt_fb : ∀ x ∈ Set.Ioo a b, f b < f x := by
    intro x hx
    exact hanti (Set.mem_Icc.mpr ⟨hx.1.le, hx.2.le⟩)
      (Set.mem_Icc.mpr ⟨hab.le, le_refl b⟩) hx.2
  have hInt1 : 0 < ∫ x in a..b, (f x - f b) := by
    apply intervalIntegral.integral_pos hab (hcont.sub continuousOn_const)
    · intro x hx
      rcases eq_or_lt_of_le hx.2 with hxb | hxb
      · rw [← hxb]
        simp
      · exact le_of_lt (sub_pos.mpr (hf_gt_fb x ⟨hx.1, hxb⟩))
    · refine ⟨(a + b) / 2, ?_, ?_⟩
      · constructor <;> linarith
      · have hm : a < (a + b) / 2 ∧ (a + b) / 2 < b := by constructor <;> linarith
        exact sub_pos.mpr (hf_gt_fb _ hm)
  have hintf : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab.le
  have hintconst : IntervalIntegrable (fun _ : ℝ => f b) volume a b :=
    continuous_const.intervalIntegrable a b
  have hA2 : f b * (b - a) < ∫ x in a..b, f x := by
    have hsubint : (∫ x in a..b, (f x - f b)) = (∫ x in a..b, f x) - f b * (b - a) := by
      rw [intervalIntegral.integral_sub hintf hintconst, intervalIntegral.integral_const]
      rw [smul_eq_mul]
      ring
    linarith
  have hconv : StrictConvexOn ℝ (Set.Icc a b) f := by
    apply strictConvexOn_of_deriv2_pos (convex_Icc a b) hcont
    intro x hx
    rw [interior_Icc] at hx
    simpa [Function.iterate_succ, Function.iterate_one] using hderiv2pos x hx
  let L : ℝ → ℝ := fun x => f a + (x - a) * ((f b - f a) / (b - a))
  have hLa : L a = f a := by
    dsimp [L]
    ring
  have hLb : L b = f b := by
    dsimp [L]
    field_simp [hab.ne']
    ring
  have hconv_lt : ∀ x ∈ Set.Ioo a b, f x < L x := by
    intro x hx
    have hxa : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have ha_mem : a ∈ Set.Icc a b := ⟨le_refl a, hab.le⟩
    have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_refl b⟩
    have hx1 : a < x := hx.1
    have hx2 : x < b := hx.2
    let ta : ℝ := (b - x) / (b - a)
    let tb : ℝ := (x - a) / (b - a)
    have hta : 0 < ta := div_pos (by linarith) (by linarith)
    have htb : 0 < tb := div_pos (by linarith) (by linarith)
    have hsum : ta + tb = 1 := by
      dsimp [ta, tb]
      field_simp [hab.ne']
      ring
    have hpoint : ta • a + tb • b = x := by
      dsimp [ta, tb]
      field_simp [hab.ne']
      ring
    have hlt := hconv.2 ha_mem hb_mem hab.ne hta htb hsum
    rw [hpoint, smul_eq_mul, smul_eq_mul] at hlt
    have hLx : ta * f a + tb * f b = L x := by
      dsimp [L, ta, tb]
      field_simp [hab.ne']
      ring
    rwa [hLx] at hlt
  have hLcont : Continuous L := by
    dsimp [L]
    fun_prop
  let F : ℝ → ℝ := fun y => f a * y + ((f b - f a) / (b - a)) * (y - a) ^ 2 / 2
  have hderivF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (L x) x :=
    fun x _ => hasDerivAt_chord_antideriv a b (f a) (f b) x
  have hintL : IntervalIntegrable L volume a b := hLcont.intervalIntegrable a b
  have hIntL : (∫ x in a..b, L x) = (f a + f b) / 2 * (b - a) := by
    have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF hintL
    rw [hFT]
    dsimp [F]
    field_simp [hab.ne']
    ring
  have hInt2 : 0 < ∫ x in a..b, (L x - f x) := by
    apply intervalIntegral.integral_pos hab (hLcont.continuousOn.sub hcont)
    · intro x hx
      rcases eq_or_lt_of_le hx.2 with hxb | hxb
      · rw [hxb]
        simp only [Pi.sub_apply]
        rw [hLb]
        simp
      · exact le_of_lt (sub_pos.mpr (hconv_lt x ⟨hx.1, hxb⟩))
    · refine ⟨(a + b) / 2, ?_, ?_⟩
      · constructor <;> linarith
      · have hm : a < (a + b) / 2 ∧ (a + b) / 2 < b := by constructor <;> linarith
        exact sub_pos.mpr (hconv_lt _ hm)
  have hA1 : (∫ x in a..b, f x) < (f a + f b) / 2 * (b - a) := by
    have hsubint : (∫ x in a..b, (L x - f x)) = (∫ x in a..b, L x) - ∫ x in a..b, f x :=
      intervalIntegral.integral_sub hintL hintf
    linarith
  exact ⟨hA2, hA1⟩

end

end awesome_exams.ma117.midterm.y2025_fall.p1_4
