module

public import awesome_exams.ma101a.final.y2023_fall.p5.statement
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2023_fall.p5

public section

/-! # 第 5 题解答：凸函数在上有界必为常数 -/

lemma p5_proof :
    ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
      (∀ x : ℝ, f x ≤ 0) →
      (∀ x : ℝ, 0 ≤ deriv (deriv f) x) →
      ∃ c : ℝ, ∀ x : ℝ, f x = c := by
  intro f hf2 hle h2
  have hf2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
    convert hf2 using 2
    norm_num
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (F := ℝ) (n := (1 : WithTop ℕ∞))
      (f := f)).mp hf2').2.2
  have hdiff : Differentiable ℝ f := hf2.differentiable (by norm_num)
  have hdiff_deriv : Differentiable ℝ (deriv f) :=
    hf1.differentiable (by norm_num)
  have hmono : Monotone (deriv f) := monotone_of_deriv_nonneg hdiff_deriv h2
  have hconv : ConvexOn ℝ Set.univ f := hmono.convexOn_univ_of_deriv hdiff
  have htangent : ∀ x y : ℝ, y ≠ x → f x + deriv f x * (y - x) ≤ f y := by
    intro x y hyx
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · -- y < x
      have hle_slope := hconv.slope_le_deriv (S := Set.univ)
        (Set.mem_univ y) (Set.mem_univ x) hlt (hdiff.differentiableAt (x := x))
      rw [slope_def_field] at hle_slope
      have hpos : 0 < x - y := by linarith
      have hm : f x - f y ≤ deriv f x * (x - y) :=
        (div_le_iff₀ hpos).mp hle_slope
      nlinarith
    · -- x < y
      have hle_slope := hconv.deriv_le_slope (S := Set.univ)
        (Set.mem_univ x) (Set.mem_univ y) hgt (hdiff.differentiableAt (x := x))
      rw [slope_def_field] at hle_slope
      have hpos : 0 < y - x := by linarith
      have hm : deriv f x * (y - x) ≤ f y - f x :=
        (le_div_iff₀ hpos).mp hle_slope
      linarith
  have hzero : ∀ x : ℝ, deriv f x = 0 := by
    intro x
    by_contra hxne
    set d : ℝ := deriv f x with hd_def
    have hdne : d ≠ 0 := hxne
    have hnum_pos : 0 < 1 - f x := by linarith [hle x]
    let y : ℝ := x + (1 - f x) / d
    have hyx : y ≠ x := by
      intro hy_eq
      have hdiv : (1 - f x) / d = 0 := by
        dsimp [y] at hy_eq
        linarith
      rcases (div_eq_zero_iff).mp hdiv with h1 | h1
      · linarith
      · exact hdne h1
    have htan := htangent x y hyx
    have hdy : y - x = (1 - f x) / d := by
      dsimp [y]
      ring
    have hval : f x + d * (y - x) = 1 := by
      rw [hdy]
      field_simp [hdne]
      ring
    have hfy_ge : 1 ≤ f y := by linarith
    have hfy_le : f y ≤ 0 := hle y
    linarith
  have hconst : ∀ x y : ℝ, f x = f y := is_const_of_deriv_eq_zero hdiff hzero
  exact ⟨f 0, fun x => hconst x 0⟩

theorem p5 : p5_stmt := p5_proof

end

end awesome_exams.ma101a.final.y2023_fall.p5
