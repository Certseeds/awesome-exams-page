module

public import awesome_exams.ma117.final.y2023_fall.p1_2.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open Set

namespace awesome_exams.ma117.final.y2023_fall.p1_2

public section

private lemma f1_2_hasDerivAt (C x : ℝ) (hx : 0 < x) :
    HasDerivAt (f1_2 C) (1 / x - 1 / Real.exp 1) x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have hlog : HasDerivAt (fun y : ℝ => Real.log y) x⁻¹ x := Real.hasDerivAt_log hxne
  have hlin : HasDerivAt (fun y : ℝ => y / Real.exp 1) (1 / Real.exp 1) x := by
    have h := (hasDerivAt_id' x).div_const (Real.exp 1)
    convert h using 1
  have h := (hlog.sub hlin).add_const C
  convert h using 1
  · funext y
    simp [f1_2]
  · simp only [one_div]

private lemma f1_2_continuousOn_Ioi (C : ℝ) :
    ContinuousOn (f1_2 C) (Set.Ioi (0 : ℝ)) := by
  intro x hx
  exact (f1_2_hasDerivAt C x hx).continuousAt.continuousWithinAt

private lemma f1_2_strictMonoOn (C : ℝ) :
    StrictMonoOn (f1_2 C) (Set.Ioo (0 : ℝ) (Real.exp 1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) (Real.exp 1))
  · exact (f1_2_continuousOn_Ioi C).mono (fun x hx => hx.1)
  · intro x hx
    rw [interior_Ioo] at hx
    have hxpos : 0 < x := hx.1
    have hxlt : x < Real.exp 1 := hx.2
    have hderiv : deriv (f1_2 C) x = 1 / x - 1 / Real.exp 1 :=
      (f1_2_hasDerivAt C x hxpos).deriv
    rw [hderiv]
    have hlt : 1 / Real.exp 1 < 1 / x := one_div_lt_one_div_of_lt hxpos hxlt
    linarith

private lemma f1_2_strictAntiOn (C : ℝ) :
    StrictAntiOn (f1_2 C) (Set.Ioi (Real.exp 1)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (Real.exp 1))
  · exact (f1_2_continuousOn_Ioi C).mono (fun x hx =>
      lt_trans (Real.exp_pos 1) hx)
  · intro x hx
    rw [interior_Ioi] at hx
    have hxgt : Real.exp 1 < x := hx
    have hxpos : 0 < x := lt_trans (Real.exp_pos 1) hxgt
    have hderiv : deriv (f1_2 C) x = 1 / x - 1 / Real.exp 1 :=
      (f1_2_hasDerivAt C x hxpos).deriv
    rw [hderiv]
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlt : 1 / x < 1 / Real.exp 1 := one_div_lt_one_div_of_lt hepos hxgt
    linarith

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt
  intro C hC
  let xlow : ℝ := Real.exp (-C - 1)
  let xhigh : ℝ := Real.exp (C + 2)
  let e : ℝ := Real.exp 1
  have hxlow_pos : 0 < xlow := Real.exp_pos _
  have hxhigh_pos : 0 < xhigh := Real.exp_pos _
  have he_pos : 0 < e := Real.exp_pos 1
  have hfl_neg : f1_2 C xlow < 0 := by
    have hlog : Real.log xlow = -C - 1 := by
      dsimp [xlow]
      rw [Real.log_exp]
    have hdiv_pos : 0 < xlow / Real.exp 1 := div_pos hxlow_pos he_pos
    unfold f1_2
    rw [hlog]
    linarith
  have hfe_pos : 0 < f1_2 C e := by
    have hlog : Real.log e = 1 := by
      dsimp [e]
      rw [Real.log_exp]
    have hdiv : e / Real.exp 1 = 1 := by
      dsimp [e]
      field_simp [he_pos.ne']
    unfold f1_2
    rw [hlog, hdiv]
    linarith
  have hfh_neg : f1_2 C xhigh < 0 := by
    have hlog : Real.log xhigh = C + 2 := by
      dsimp [xhigh]
      rw [Real.log_exp]
    have hdiv : xhigh / Real.exp 1 = Real.exp (C + 1) := by
      dsimp [xhigh]
      rw [← Real.exp_sub]
      congr 1
      ring
    have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp 1
      linarith
    have hgtC : C + 1 < Real.exp C := Real.add_one_lt_exp (ne_of_gt hC)
    have hprod : 2 * (C + 1) < Real.exp (C + 1) := by
      rw [Real.exp_add]
      have hposC : 0 < Real.exp C := Real.exp_pos C
      have h1 : 2 * (C + 1) < 2 * Real.exp C := by nlinarith
      have h2 : 2 * Real.exp C ≤ Real.exp C * Real.exp 1 := by
        have h := mul_le_mul_of_nonneg_right he1_ge2 (le_of_lt hposC)
        rwa [mul_comm (Real.exp 1) (Real.exp C)] at h
      linarith
    unfold f1_2
    rw [hlog, hdiv]
    linarith
  have hxlow_lt_e : xlow < e := by
    dsimp [xlow, e]
    rw [Real.exp_lt_exp]
    linarith
  have he_lt_xhigh : e < xhigh := by
    dsimp [e, xhigh]
    rw [Real.exp_lt_exp]
    linarith
  have hcont_low : ContinuousOn (f1_2 C) (Set.Icc xlow e) := by
    exact (f1_2_continuousOn_Ioi C).mono (fun x hx => by
      change (0 : ℝ) < x
      have hx1 : xlow ≤ x := hx.1
      linarith)
  have hcont_high : ContinuousOn (f1_2 C) (Set.Icc e xhigh) := by
    exact (f1_2_continuousOn_Ioi C).mono (fun x hx => by
      change (0 : ℝ) < x
      have hx1 : e ≤ x := hx.1
      linarith)
  have hmem_l : (0 : ℝ) ∈ Set.Icc (f1_2 C xlow) (f1_2 C e) :=
    ⟨le_of_lt hfl_neg, le_of_lt hfe_pos⟩
  have himg_l := intermediate_value_Icc (le_of_lt hxlow_lt_e) hcont_low hmem_l
  obtain ⟨x1, hx1mem, hx1val⟩ := himg_l
  have hmem_h : (0 : ℝ) ∈ Set.Icc (f1_2 C xhigh) (f1_2 C e) :=
    ⟨le_of_lt hfh_neg, le_of_lt hfe_pos⟩
  have himg_h := intermediate_value_Icc' (le_of_lt he_lt_xhigh) hcont_high hmem_h
  obtain ⟨x2, hx2mem, hx2val⟩ := himg_h
  have hx1_gt_low : xlow < x1 := by
    refine lt_of_le_of_ne hx1mem.1 ?_
    intro h
    rw [h.symm] at hx1val
    linarith
  have hx1_lt_e : x1 < e := by
    refine lt_of_le_of_ne hx1mem.2 ?_
    intro h
    rw [h] at hx1val
    linarith
  have hx2_gt_e : e < x2 := by
    refine lt_of_le_of_ne hx2mem.1 ?_
    intro h
    rw [h.symm] at hx2val
    linarith
  have hx1_pos : 0 < x1 := lt_trans hxlow_pos hx1_gt_low
  have hx1_lt_x2 : x1 < x2 := lt_trans hx1_lt_e hx2_gt_e
  refine ⟨x1, x2, hx1_pos, hx1_lt_x2, hx1val, hx2val, ?_⟩
  intro x hxpos hfx0
  by_cases hxlt : x < e
  · left
    have hmono := f1_2_strictMonoOn C
    have hxmem0 : x ∈ Set.Ioo (0 : ℝ) (Real.exp 1) := ⟨hxpos, by simpa [e] using hxlt⟩
    have hx1mem0 : x1 ∈ Set.Ioo (0 : ℝ) (Real.exp 1) :=
      ⟨hx1_pos, by simpa [e] using hx1_lt_e⟩
    have heq : f1_2 C x = f1_2 C x1 := by rw [hfx0, hx1val]
    exact hmono.injOn hxmem0 hx1mem0 heq
  · by_cases hxeq : x = e
    · exfalso
      rw [hxeq] at hfx0
      linarith
    · right
      have hxgt : e < x := lt_of_le_of_ne (le_of_not_gt hxlt) (Ne.symm hxeq)
      have hanti := f1_2_strictAntiOn C
      have hxmem0 : x ∈ Set.Ioi (Real.exp 1) := by simpa [e] using hxgt
      have hx2mem0 : x2 ∈ Set.Ioi (Real.exp 1) := by simpa [e] using hx2_gt_e
      have heq : f1_2 C x = f1_2 C x2 := by rw [hfx0, hx2val]
      exact hanti.injOn hxmem0 hx2mem0 heq

end

end awesome_exams.ma117.final.y2023_fall.p1_2
