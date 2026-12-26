module

public import awesome_exams.ma127.midterm.y2018_spring_2.p1_4.statement
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_4

open Filter
open scoped Topology

@[expose] public section

private lemma term14_pos (n : ℕ) : 0 < term14 n := by
  unfold term14
  positivity

private lemma norm_term14 (n : ℕ) : ‖term14 n‖ = term14 n := by
  rw [Real.norm_eq_abs, abs_of_pos (term14_pos n)]

private lemma term14_ratio (n : ℕ) :
    term14 (n + 1) / term14 n =
      ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) /
        ((3 * (n : ℝ) + 4) * (3 * (n : ℝ) + 5) * (3 * (n : ℝ) + 6)) := by
  unfold term14
  simp only [Nat.factorial_succ]
  have hden : Nat.factorial (3 * (n + 1 + 1)) =
      (3 * (n + 1) + 3) * (3 * (n + 1) + 2) * (3 * (n + 1) + 1) *
        Nat.factorial (3 * (n + 1)) := by
    have harg : 3 * (n + 1 + 1) = 3 * (n + 1) + 3 := by ring
    rw [harg]
    rw [Nat.factorial_succ (3 * (n + 1) + 2),
      show 3 * (n + 1) + 3 = (3 * (n + 1) + 2) + 1 by ring]
    rw [Nat.factorial_succ (3 * (n + 1) + 1),
      show 3 * (n + 1) + 2 = (3 * (n + 1) + 1) + 1 by ring]
    rw [Nat.factorial_succ (3 * (n + 1))]
    ring
  rw [hden]
  push_cast
  field_simp
  ring

private lemma term14_ratio_tendsto :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) /
        ((3 * (n : ℝ) + 4) * (3 * (n : ℝ) + 5) * (3 * (n : ℝ) + 6)))
      atTop (𝓝 (1 / 27 : ℝ)) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / (3 * (n : ℝ) + 4))
      atTop (𝓝 (1 / 3 : ℝ)) := by
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (2 : ℝ) 4 1 (d := 3)
      (by norm_num : (3 : ℝ) ≠ 0)
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have h1 : (4 : ℝ) + 3 * (n : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) * (n : ℝ) + 4 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 3) / (3 * (n : ℝ) + 5))
      atTop (𝓝 (1 / 3 : ℝ)) := by
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (3 : ℝ) 5 1 (d := 3)
      (by norm_num : (3 : ℝ) ≠ 0)
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have h1 : (5 : ℝ) + 3 * (n : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) * (n : ℝ) + 5 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 4) / (3 * (n : ℝ) + 6))
      atTop (𝓝 (1 / 3 : ℝ)) := by
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (4 : ℝ) 6 1 (d := 3)
      (by norm_num : (3 : ℝ) ≠ 0)
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have h1 : (6 : ℝ) + 3 * (n : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) * (n : ℝ) + 6 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have h123 := (h1.mul h2).mul h3
  have hfun : (fun n : ℕ => (((n : ℝ) + 2) / (3 * (n : ℝ) + 4)) *
      (((n : ℝ) + 3) / (3 * (n : ℝ) + 5)) * (((n : ℝ) + 4) / (3 * (n : ℝ) + 6))) =
      fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) /
        ((3 * (n : ℝ) + 4) * (3 * (n : ℝ) + 5) * (3 * (n : ℝ) + 6)) := by
    funext n
    have h1 : (3 : ℝ) * (n : ℝ) + 4 ≠ 0 := by positivity
    have h2 : (3 : ℝ) * (n : ℝ) + 5 ≠ 0 := by positivity
    have h3 : (3 : ℝ) * (n : ℝ) + 6 ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  have hlim : (1 / 3 : ℝ) * (1 / 3 : ℝ) * (1 / 3 : ℝ) = 1 / 27 := by norm_num
  rw [hfun, hlim] at h123
  exact h123

theorem p1_4 : p1_4_stmt := by
  unfold p1_4_stmt
  have hsumm : Summable term14 := by
    refine summable_of_ratio_test_tendsto_lt_one (f := term14) (l := 1 / 27)
      (by norm_num) ?_ ?_
    · exact Eventually.of_forall fun n => (term14_pos n).ne'
    · have hfun : (fun n : ℕ => ‖term14 (n + 1)‖ / ‖term14 n‖) =
          fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) /
            ((3 * (n : ℝ) + 4) * (3 * (n : ℝ) + 5) * (3 * (n : ℝ) + 6)) := by
        funext n
        rw [norm_term14 (n + 1), norm_term14 n, term14_ratio n]
      rw [hfun]
      exact term14_ratio_tendsto
  have habs : absSeries14 := by
    unfold absSeries14
    exact hsumm.congr (fun n => (abs_of_pos (term14_pos n)).symm)
  have hseries : series14 := by
    unfold series14
    refine Summable.mono_filter (f := term14) (L₁ := SummationFilter.conditional ℕ)
      (L₂ := SummationFilter.unconditional ℕ) hsumm ?_
    simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)
  exact ⟨hseries, habs⟩

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_4
