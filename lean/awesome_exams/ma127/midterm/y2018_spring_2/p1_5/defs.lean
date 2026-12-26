module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_5

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）1-5 的给定对象

题面级数
$$\sum_{n=1}^{\infty}(-1)^n\bigl(\sqrt{n^2+1}-n\bigr).$$
通项从 $n=1$ 起，为忠实题面用指标平移 `n + 1` 表示第 $n+1$ 项。
级数收敛按通常部分和极限语义 `SummationFilter.conditional ℕ` 表示，
绝对收敛为绝对值级数的无条件可和 `Summable`。
-/

/-- 第 1-5 题级数的通项（指标平移后）
$a_n=(-1)^{n+1}\bigl(\sqrt{(n+1)^2+1}-(n+1)\bigr)$。 -/
noncomputable def term15 (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) *
    (Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) - ((n : ℝ) + 1))

/-- 级数按部分和意义收敛（条件收敛亦计入）。 -/
noncomputable def series15 : Prop :=
  Summable (fun n : ℕ => term15 n) (SummationFilter.conditional ℕ)

/-- 级数绝对收敛（绝对值级数可和）。 -/
noncomputable def absSeries15 : Prop :=
  Summable (fun n : ℕ => |term15 n|)

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_5
