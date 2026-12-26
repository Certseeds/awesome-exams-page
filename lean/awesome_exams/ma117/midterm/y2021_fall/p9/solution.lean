module

public import awesome_exams.ma117.midterm.y2021_fall.p9.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p9

open Filter Topology MeasureTheory Set

public section

private lemma amgm {u : ℝ} (hu : 0 < u) : 2 * Real.sqrt 2 ≤ u + 2 / u := by
  have hsq : 0 ≤ (u - Real.sqrt 2) ^ 2 := sq_nonneg _
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : 2 * Real.sqrt 2 - u ≤ 2 / u := by
    rw [le_div_iff₀ hu]
    nlinarith [hsq, hs2]
  linarith

private lemma expr_eq_gen {s c : ℝ} (hs : s ≠ 0) (hc : c ≠ 0)
    (hsq : s ^ 2 + c ^ 2 = 1) (hp1 : s + c ≠ 1) :
    s + c + s / c + c / s + 1 / c + 1 / s
      = (s + c) + 2 / ((s + c) - 1) := by
  have hp1' : s + c - 1 ≠ 0 := sub_ne_zero.mpr hp1
  field_simp [hs, hc, hp1']
  linear_combination (s + c) * hsq

private lemma lower_bound (x : ℝ) :
    2 * Real.sqrt 2 - 1 ≤ |Real.sin x + Real.cos x + Real.tan x +
      Real.cos x / Real.sin x + 1 / Real.cos x + 1 / Real.sin x| := by
  set s : ℝ := Real.sin x with hs_def
  set c : ℝ := Real.cos x with hc_def
  have hs2c2 : s ^ 2 + c ^ 2 = 1 := by
    rw [hs_def, hc_def]
    exact Real.sin_sq_add_cos_sq x
  have hle2 : 2 * Real.sqrt 2 - 1 ≤ 2 := by
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have h2sqrt_gt_one : 1 < 2 * Real.sqrt 2 := by
    have h := Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hbase : Real.sin x + Real.cos x + Real.tan x + Real.cos x / Real.sin x +
      1 / Real.cos x + 1 / Real.sin x
      = s + c + s / c + c / s + 1 / c + 1 / s := by
    rw [Real.tan_eq_sin_div_cos, ← hs_def, ← hc_def]
  rw [hbase]
  by_cases hdeg : s = 0 ∨ c = 0
  · rcases hdeg with hs0 | hc0
    · have hc2 : c ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hc2 with hc1 | hc1
      · have hexpr : |s + c + s / c + c / s + 1 / c + 1 / s| = 2 := by
          simp [hs0, hc1]
          norm_num
        rw [hexpr]
        exact hle2
      · have hexpr : |s + c + s / c + c / s + 1 / c + 1 / s| = 2 := by
          simp [hs0, hc1]
          norm_num
        rw [hexpr]
        exact hle2
    · have hs2 : s ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hs2 with hs1 | hs1
      · have hexpr : |s + c + s / c + c / s + 1 / c + 1 / s| = 2 := by
          simp [hc0, hs1]
          norm_num
        rw [hexpr]
        exact hle2
      · have hexpr : |s + c + s / c + c / s + 1 / c + 1 / s| = 2 := by
          simp [hc0, hs1]
          norm_num
        rw [hexpr]
        exact hle2
  · have hsne : s ≠ 0 := by
      intro h
      exact hdeg (Or.inl h)
    have hcne : c ≠ 0 := by
      intro h
      exact hdeg (Or.inr h)
    have hp_ne_one : s + c ≠ 1 := by
      intro hp1
      have hmul : s * c = 0 := by nlinarith
      exact mul_ne_zero hsne hcne hmul
    have hE := expr_eq_gen hsne hcne hs2c2 hp_ne_one
    rw [hE]
    set p : ℝ := s + c with hp_def
    have hp_ne_one' : p ≠ 1 := hp_ne_one
    rcases lt_or_gt_of_ne hp_ne_one' with hp_lt | hp_gt
    · set u : ℝ := 1 - p with hu_def
      have hu_pos : 0 < u := by linarith
      have hamgm := amgm hu_pos
      have hneg : p + 2 / (p - 1) = -(u + 2 / u - 1) := by
        have hp_eq : p = 1 - u := by rw [hu_def]; ring
        rw [hp_eq]
        have hden : 1 - u - 1 = -u := by ring
        rw [hden]
        have hu_ne : u ≠ 0 := ne_of_gt hu_pos
        have hnu_ne : -u ≠ 0 := neg_ne_zero.mpr hu_ne
        field_simp [hu_ne, hnu_ne]
        ring
      rw [hneg, abs_neg]
      have hnonneg : 0 ≤ u + 2 / u - 1 := by
        have h2u : 0 < 2 / u := div_pos (by norm_num) hu_pos
        linarith
      rw [abs_of_nonneg hnonneg]
      linarith [hamgm]
    · set u : ℝ := p - 1 with hu_def
      have hu_pos : 0 < u := by linarith
      have hamgm := amgm hu_pos
      have heq : p + 2 / (p - 1) = 1 + (u + 2 / u) := by
        have hp_eq : p = 1 + u := by rw [hu_def]; ring
        rw [hp_eq]
        have hu_ne : u ≠ 0 := ne_of_gt hu_pos
        field_simp [hu_ne]
        ring
      have hnonneg : 0 ≤ p + 2 / (p - 1) := by
        rw [heq]
        have h2u : 0 < 2 / u := div_pos (by norm_num) hu_pos
        linarith
      rw [abs_of_nonneg hnonneg, heq]
      linarith [hamgm]

theorem p9 : p9_stmt := by
  unfold p9_stmt
  refine ⟨?_, ?_⟩
  · rw [Set.mem_range]
    let r : ℝ := Real.sqrt 2
    let p : ℝ := 1 - r
    let yv : ℝ := p / r
    have hr_pos : 0 < r := by
      dsimp only [r]
      exact Real.sqrt_pos.mpr (by norm_num)
    have hr_sq : r ^ 2 = 2 := by
      dsimp only [r]
      exact Real.sq_sqrt (by norm_num)
    have hr_ge_one : 1 ≤ r := by
      dsimp only [r]
      exact Real.one_le_sqrt.mpr (by norm_num)
    have hy_low : -1 ≤ yv := by
      dsimp only [yv]
      rw [le_div_iff₀ hr_pos]
      dsimp only [p]
      linarith
    have hy_high : yv ≤ 1 := by
      dsimp only [yv]
      rw [div_le_iff₀ hr_pos]
      dsimp only [p]
      linarith [hr_ge_one]
    let x0 : ℝ := Real.arcsin yv - Real.pi / 4
    have hsin_arc : Real.sin (Real.arcsin yv) = yv := Real.sin_arcsin hy_low hy_high
    have hshift : x0 + Real.pi / 4 = Real.arcsin yv := by
      dsimp only [x0]
      ring
    have hsin_shift : Real.sin (x0 + Real.pi / 4) = yv := by
      rw [hshift, hsin_arc]
    have hpsum : Real.sin x0 + Real.cos x0 = p := by
      have hmul : r * Real.sin (x0 + Real.pi / 4) = r * yv := by rw [hsin_shift]
      have hrewrite : r * Real.sin (x0 + Real.pi / 4) = Real.sin x0 + Real.cos x0 := by
        rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
        have hcoef : r * (r / 2) = 1 := by
          dsimp only [r]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        have hsplit : r * (Real.sin x0 * (r / 2) + Real.cos x0 * (r / 2))
            = (r * (r / 2)) * Real.sin x0 + (r * (r / 2)) * Real.cos x0 := by ring
        rw [hsplit, hcoef]
        ring
      rw [hrewrite] at hmul
      have hry : r * yv = p := by
        dsimp only [yv, p]
        field_simp [hr_pos.ne']
      rw [hmul, hry]
    have hsq_sum : Real.sin x0 ^ 2 + Real.cos x0 ^ 2 = 1 := Real.sin_sq_add_cos_sq x0
    have hq : Real.sin x0 * Real.cos x0 = p := by
      have hrel : (Real.sin x0 + Real.cos x0) ^ 2
          = 1 + 2 * (Real.sin x0 * Real.cos x0) := by
        nlinarith [hsq_sum]
      rw [hpsum] at hrel
      dsimp only [p] at hrel ⊢
      have hp2 : (1 - r) ^ 2 = 3 - 2 * r := by nlinarith [hr_sq]
      rw [hp2] at hrel
      linarith
    have hr_ne_one : r ≠ 1 := by
      intro h
      have hsq1 : r ^ 2 = 1 := by rw [h]; norm_num
      linarith [hr_sq, hsq1]
    have hp_ne_zero : p ≠ 0 := by
      dsimp only [p]
      intro h0
      exact hr_ne_one (by linarith)
    have hp_ne_one : p ≠ 1 := by
      dsimp only [p]
      intro h1
      have hr0 : r = 0 := by linarith
      linarith [hr_pos]
    have hq_ne : Real.sin x0 * Real.cos x0 ≠ 0 := by
      rw [hq]
      exact hp_ne_zero
    have hsne : Real.sin x0 ≠ 0 := (mul_ne_zero_iff.mp hq_ne).1
    have hcne : Real.cos x0 ≠ 0 := (mul_ne_zero_iff.mp hq_ne).2
    have hsin_cos_ne_one : Real.sin x0 + Real.cos x0 ≠ 1 := by
      rw [hpsum]
      exact hp_ne_one
    have hexpr : Real.sin x0 + Real.cos x0 + Real.tan x0 + Real.cos x0 / Real.sin x0 +
        1 / Real.cos x0 + 1 / Real.sin x0 = 1 - 2 * Real.sqrt 2 := by
      rw [Real.tan_eq_sin_div_cos]
      rw [expr_eq_gen hsne hcne hsq_sum hsin_cos_ne_one]
      rw [hpsum]
      dsimp only [p]
      have hden : 1 - r - 1 = -r := by ring
      rw [hden]
      have hdiv : 2 / (-r) = -r := by
        have hr_ne : r ≠ 0 := hr_pos.ne'
        have hnr_ne : -r ≠ 0 := neg_ne_zero.mpr hr_ne
        field_simp [hr_ne, hnr_ne]
        nlinarith [hr_sq]
      rw [hdiv]
      dsimp only [r]
      ring
    have hx0_eq : |Real.sin x0 + Real.cos x0 + Real.tan x0 + Real.cos x0 / Real.sin x0 +
        1 / Real.cos x0 + 1 / Real.sin x0| = 2 * Real.sqrt 2 - 1 := by
      rw [hexpr]
      rw [abs_of_neg]
      · ring
      · have h2sqrt_gt_one : 1 < 2 * Real.sqrt 2 := by
          have h := Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)
          linarith
        linarith
    exact ⟨x0, hx0_eq⟩
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact lower_bound x

end

end awesome_exams.ma117.midterm.y2021_fall.p9
