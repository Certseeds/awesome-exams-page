module

public import awesome_exams.ma102a.midterm.y2023_spring.p8.statement

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter Topology

namespace awesome_exams.ma102a.midterm.y2023_spring.p8

public section

private lemma isOpen_y_ne_zero : IsOpen {p : Fin 2 → ℝ | p 1 ≠ 0} :=
  isOpen_ne.preimage (continuous_apply 1)

private lemma cutNegXAxis_isOpen : IsOpen cutNegXAxis :=
  (isOpen_lt continuous_const (continuous_apply 0)).union isOpen_y_ne_zero

private lemma cutPosXAxis_isOpen : IsOpen cutPosXAxis :=
  (isOpen_lt (continuous_apply 0) continuous_const).union isOpen_y_ne_zero

private lemma rightHalfPlane_isOpen : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const (continuous_apply 0)

private lemma cutNegXAxis_isConnected : IsConnected cutNegXAxis := by
  have hq : (![1, 0] : Fin 2 → ℝ) ∈ cutNegXAxis := by
    norm_num [cutNegXAxis]
  have hstar : StarConvex ℝ (![1, 0] : Fin 2 → ℝ) cutNegXAxis := by
    intro y hy a b ha hb hab
    simp only [cutNegXAxis, Set.mem_ofPred_eq] at hy ⊢
    by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      left
      simp [Pi.add_apply, ha1]
    · rcases hy with hy0 | hy1
      · left
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        rcases lt_or_eq_of_le ha with ha' | rfl
        · nlinarith [mul_nonneg hb (le_of_lt hy0)]
        · have hb1 : b = 1 := by linarith
          simp [hb1, hy0]
      · right
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero, mul_zero, zero_add]
        exact mul_ne_zero hb0 hy1
  exact (hstar.isPathConnected hq).isConnected

private lemma cutPosXAxis_isConnected : IsConnected cutPosXAxis := by
  have hq : (![-1, 0] : Fin 2 → ℝ) ∈ cutPosXAxis := by
    norm_num [cutPosXAxis]
  have hstar : StarConvex ℝ (![-1, 0] : Fin 2 → ℝ) cutPosXAxis := by
    intro y hy a b ha hb hab
    simp only [cutPosXAxis, Set.mem_ofPred_eq] at hy ⊢
    by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      left
      simp [Pi.add_apply, ha1]
    · rcases hy with hy0 | hy1
      · left
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        rcases lt_or_eq_of_le ha with ha' | rfl
        · have hby : b * y 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy0)
          nlinarith
        · have hb1 : b = 1 := by linarith
          simp [hb1, hy0]
      · right
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero, mul_zero, zero_add]
        exact mul_ne_zero hb0 hy1
  exact (hstar.isPathConnected hq).isConnected

private lemma rightHalfPlane_isConnected : IsConnected rightHalfPlane := by
  have hq : (![1, 0] : Fin 2 → ℝ) ∈ rightHalfPlane := by
    norm_num [rightHalfPlane]
  have hstar : StarConvex ℝ (![1, 0] : Fin 2 → ℝ) rightHalfPlane := by
    intro y hy a b ha hb hab
    simp only [rightHalfPlane, Set.mem_ofPred_eq] at hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · nlinarith [mul_nonneg hb (le_of_lt hy)]
    · have hb1 : b = 1 := by linarith
      simp [hb1, hy]
  exact (hstar.isPathConnected hq).isConnected

private lemma cutNegXAxis_isRegion : IsRegion cutNegXAxis :=
  ⟨cutNegXAxis_isOpen, cutNegXAxis_isConnected⟩

private lemma cutPosXAxis_isRegion : IsRegion cutPosXAxis :=
  ⟨cutPosXAxis_isOpen, cutPosXAxis_isConnected⟩

private lemma rightHalfPlane_isRegion : IsRegion rightHalfPlane :=
  ⟨rightHalfPlane_isOpen, rightHalfPlane_isConnected⟩

/-- 若集合内点的第二坐标均非零，且上下半平面各有公共点，则不连通。 -/
private lemma not_isConnected_of_split_y (s : Set (Fin 2 → ℝ))
    (hs : ∀ p ∈ s, p 1 ≠ 0) (hu : ∃ p ∈ s, 0 < p 1) (hv : ∃ p ∈ s, p 1 < 0) :
    ¬ IsConnected s := by
  intro hconn
  let U : Set (Fin 2 → ℝ) := {p | 0 < p 1}
  let V : Set (Fin 2 → ℝ) := {p | p 1 < 0}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply 1)
  have hV : IsOpen V := isOpen_lt (continuous_apply 1) continuous_const
  have hcov : s ⊆ U ∪ V := by
    intro p hp
    have hne := hs p hp
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'
  have hsu : (s ∩ U).Nonempty := by
    obtain ⟨p, hp, hpy⟩ := hu
    exact ⟨p, hp, hpy⟩
  have hsv : (s ∩ V).Nonempty := by
    obtain ⟨p, hp, hpy⟩ := hv
    exact ⟨p, hp, hpy⟩
  obtain ⟨x, _, hxUV⟩ := hconn.2 U V hU hV hcov hsu hsv
  have h1 : 0 < x 1 := hxUV.1
  have h2 : x 1 < 0 := hxUV.2
  linarith

private lemma closure_rightHalfPlane :
    closure rightHalfPlane = {p : Fin 2 → ℝ | 0 ≤ p 0} := by
  apply Set.Subset.antisymm
  · apply closure_minimal
    · intro p hp
      have hp0 : 0 < p 0 := hp
      exact le_of_lt hp0
    · exact isClosed_le continuous_const (continuous_apply 0)
  · intro p hp
    have hp0 : 0 ≤ p 0 := hp
    have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := by
      intro k
      positivity
    let q : ℕ → Fin 2 → ℝ := fun k => ![p 0 + 1 / ((k : ℝ) + 1), p 1]
    have hq_mem : ∀ k : ℕ, q k ∈ rightHalfPlane := by
      intro k
      change 0 < p 0 + 1 / ((k : ℝ) + 1)
      linarith [hpos k]
    have hlim : Tendsto q atTop (𝓝 p) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · change Tendsto (fun k : ℕ => p 0 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (p 0))
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · change Tendsto (fun _ : ℕ => p 1) atTop (𝓝 (p 1))
        exact tendsto_const_nhds
    exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hq_mem)

theorem p8_1 : p8_1_stmt := by
  intro n D1 D2 h1 h2 hint
  exact ⟨h1.1.union h2.1, h1.2.union hint h2.2⟩

theorem p8_2 : p8_2_stmt := by
  refine ⟨cutNegXAxis, cutPosXAxis, cutNegXAxis_isRegion, cutPosXAxis_isRegion, ?_, ?_⟩
  · refine ⟨![0, 1], ?_, ?_⟩ <;> simp [cutNegXAxis, cutPosXAxis]
  · intro hreg
    refine not_isConnected_of_split_y (cutNegXAxis ∩ cutPosXAxis) ?_ ?_ ?_ hreg.2
    · intro p hp
      rcases hp.1 with hx | hy
      · rcases hp.2 with hx' | hy'
        · linarith
        · exact hy'
      · exact hy
    · exact ⟨![0, 1], by simp [cutNegXAxis, cutPosXAxis], by norm_num⟩
    · exact ⟨![0, -1], by simp [cutNegXAxis, cutPosXAxis], by norm_num⟩

theorem p8_3 : p8_3_stmt := by
  refine ⟨cutNegXAxis, rightHalfPlane, cutNegXAxis_isRegion, rightHalfPlane_isRegion, ?_, ?_⟩
  · exact ⟨![1, 0], by norm_num [cutNegXAxis], by norm_num [rightHalfPlane]⟩
  · intro hreg
    rw [closure_rightHalfPlane] at hreg
    refine not_isConnected_of_split_y
      (cutNegXAxis \ {p : Fin 2 → ℝ | 0 ≤ p 0}) ?_ ?_ ?_ hreg.2
    · intro p hp
      change (0 < p 0 ∨ p 1 ≠ 0) ∧ ¬ 0 ≤ p 0 at hp
      by_contra hy
      have hx : p 0 < 0 := lt_of_not_ge hp.2
      rcases hp.1 with hx' | hy'
      · linarith
      · exact hy' hy
    · exact ⟨![-1, 1], ⟨by norm_num [cutNegXAxis], by norm_num⟩, by norm_num⟩
    · exact ⟨![-1, -1], ⟨by norm_num [cutNegXAxis], by norm_num⟩, by norm_num⟩

theorem p8 : p8_stmt := ⟨p8_1, p8_2, p8_3⟩

end

end awesome_exams.ma102a.midterm.y2023_spring.p8
