module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_3

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）1-3 的给定对象

题面级数
$$\sum_{n=1}^{\infty}\frac{1}{n\sqrt[n]{n}}.$$
通项从 $n=1$ 起，为忠实题面用指标平移 `n + 1` 表示第 $n+1$ 项；
其中 $\sqrt[n]{n}=n^{1/n}$ 用实指数幂表示。
级数收敛按通常部分和极限语义 `SummationFilter.conditional ℕ` 表示，
绝对收敛为绝对值级数的无条件可和 `Summable`。
-/

/-- 第 1-3 题级数的通项（指标平移后）
$a_n=\dfrac{1}{(n+1)\,(n+1)^{1/(n+1)}}$。 -/
noncomputable def term13 (n : ℕ) : ℝ :=
  (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1)))

/-- 级数按部分和意义收敛（条件收敛亦计入）。 -/
noncomputable def series13 : Prop :=
  Summable (fun n : ℕ => term13 n) (SummationFilter.conditional ℕ)

/-- 级数绝对收敛（绝对值级数可和）。 -/
noncomputable def absSeries13 : Prop :=
  Summable (fun n : ℕ => |term13 n|)

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_3
