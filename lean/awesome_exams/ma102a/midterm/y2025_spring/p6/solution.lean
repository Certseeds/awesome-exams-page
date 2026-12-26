module

public import awesome_exams.ma102a.midterm.y2025_spring.p6.statement
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.FDeriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p6

open Filter
open scoped Topology

public section

set_option linter.dupNamespace false in
theorem p6 : p6_stmt := by
  intro hdiff
  have hcont : ContinuousAt f (0, 0) := hdiff.continuousAt
  have hf0 : f (0, 0) = 0 := by simp [f]
  have hu_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity
  have hfu : ∀ n : ℕ, f (1 / ((n : ℝ) + 1), 0) =
      Real.exp (((n : ℝ) + 1) ^ 2) := by
    intro n
    have h0 : (0 : ℝ) ^ 2 = 0 := by ring
    unfold f
    split
    · rename_i h
      have h1 : (1 / ((n : ℝ) + 1)) = 0 := congrArg Prod.fst h
      have hpos := hu_pos n
      linarith
    · simp only [h0, add_zero]
      congr 1
      have hne : ((n : ℝ) + 1) ≠ 0 := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        positivity
      field_simp
  have hu : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1), (0 : ℝ)))
      atTop (𝓝 (0, 0)) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.prodMk_nhds tendsto_const_nhds
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hexp : Tendsto (fun n : ℕ => f (1 / ((n : ℝ) + 1), (0 : ℝ)))
      atTop atTop := by
    simp_rw [hfu]
    exact Real.tendsto_exp_atTop.comp hpow
  have hto0 : Tendsto (fun n : ℕ => f (1 / ((n : ℝ) + 1), (0 : ℝ)))
      atTop (𝓝 (0 : ℝ)) := by
    have hc := hcont.tendsto
    rw [hf0] at hc
    exact hc.comp hu
  have h1 : ∀ᶠ n : ℕ in atTop, f (1 / ((n : ℝ) + 1), (0 : ℝ)) < 1 :=
    hto0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have h2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < f (1 / ((n : ℝ) + 1), (0 : ℝ)) :=
    hexp.eventually (eventually_gt_atTop (2 : ℝ))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  linarith

end

end awesome_exams.ma102a.midterm.y2025_spring.p6
