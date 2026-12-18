module

public import awesome_exams.ma101a.midterm.y2023_fall.p5.statement
import Mathlib.Analysis.SpecialFunctions.Exp

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2023_fall.p5

open Set

public section

/-- 第 5 题：方程 $e^x+x^3-2x+1=0$ 至少有一个实根。

令 $g(x)=e^x+x^3-2x+1$。由 `fun_prop` 得 $g$ 连续；
$g(-2)=e^{-2}-3<0$（因 $e^{-2}<1$），$g(0)=2>0$。
对 $g$ 在 $[-2,0]$ 上用介值定理 `intermediate_value_Icc`，
由 $0\in[g(-2),g(0)]$ 得存在 $x\in[-2,0]$ 使 $g(x)=0$。 -/
theorem p5 : p5_stmt := by
  let g : ℝ → ℝ := fun x => Real.exp x + x ^ 3 - 2 * x + 1
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hg_neg : g (-2) < 0 := by
    have h1 : Real.exp (-2) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    simp only [g]
    norm_num
    linarith
  have hg_pos : 0 < g 0 := by
    simp only [g]
    norm_num
  have hmem : (0 : ℝ) ∈ Icc (g (-2)) (g 0) := ⟨le_of_lt hg_neg, le_of_lt hg_pos⟩
  have hsub : Icc (g (-2)) (g 0) ⊆ g '' Icc (-2) 0 :=
    intermediate_value_Icc (by norm_num) hg.continuousOn
  obtain ⟨x, -, hx⟩ := hsub hmem
  exact ⟨x, hx⟩

end

end awesome_exams.ma101a.midterm.y2023_fall.p5
