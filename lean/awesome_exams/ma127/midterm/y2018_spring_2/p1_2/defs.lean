module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_2

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）1-2 的给定对象

题面级数
$$\sum_{n=1}^{\infty}\frac{1}{n(\ln n)^2}.$$
由于 $\ln 1=0$，题面中 $n=1$ 处通项无定义（实际有效求和从 $n=2$ 开始）；
为忠实该有效范围，用指标平移 `n + 2` 表示第 $n+2$ 项。
级数收敛按通常部分和极限语义 `SummationFilter.conditional ℕ` 表示，
绝对收敛为绝对值级数的无条件可和 `Summable`。
-/

/-- 第 1-2 题级数的通项（指标平移后）
$a_n=\dfrac{1}{(n+2)(\ln(n+2))^2}$。 -/
noncomputable def term12 (n : ℕ) : ℝ :=
  (1 : ℝ) / (((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2)

/-- 级数按部分和意义收敛（条件收敛亦计入）。 -/
noncomputable def series12 : Prop :=
  Summable (fun n : ℕ => term12 n) (SummationFilter.conditional ℕ)

/-- 级数绝对收敛（绝对值级数可和）。 -/
noncomputable def absSeries12 : Prop :=
  Summable (fun n : ℕ => |term12 n|)

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_2
