module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p7

@[expose] public section

/-!
# MA127 2024 春 期中 第七题的给定对象

原题面：请分析下列 series 是 converge absolutely，converge conditionally，
还是 diverge？说明理由。
- 7-1：$\displaystyle\sum_{n=1}^{\infty}(-1)^n\sin\frac{1}{n^2}$；
- 7-2：$\displaystyle\sum_{n=1}^{\infty}\frac{(-1)^{n+1}}{2n+\sin^2n}$。

答案：
- 7-1：**绝对收敛**。$|(-1)^n\sin(1/n^2)|\le1/n^2$；
- 7-2：**条件收敛**。分母 $2n+\sin^2n$ 严格递增趋于 $+\infty$，
  由 Leibniz 判别法原级数收敛；绝对值级数
  $\sum1/(2n+\sin^2n)$ 与 $\sum1/(2n)$ 比较发散。

级数收敛按通常部分和极限语义 `SummationFilter.conditional ℕ` 表示，
绝对收敛为绝对值级数的无条件可和 `Summable`。
下标均从 $n=1$ 起，以 `n+1`（或 `n+2`，视符号幂次而定）移位表示。
-/

/-- 第 7-1 题级数通项（指标平移后）
$a_{n+1}=(-1)^{n+1}\sin\dfrac{1}{(n+1)^2}$。 -/
noncomputable def term71 (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * Real.sin (1 / (((n + 1 : ℕ) : ℝ) ^ 2))

/-- 第 7-1 题级数绝对收敛。 -/
noncomputable def absSeries71 : Prop :=
  Summable (fun n : ℕ => |term71 n|)

/-- 第 7-2 题级数通项（指标平移后）
$a_{n+1}=(-1)^{n+2}/(2(n+1)+\sin^2(n+1))$。 -/
noncomputable def term72 (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 2) /
    (2 * ((n + 1 : ℕ) : ℝ) + (Real.sin ((n + 1 : ℕ) : ℝ)) ^ 2)

/-- 第 7-2 题级数按通常部分和意义收敛（条件收敛）。 -/
noncomputable def series72 : Prop :=
  Summable (fun n : ℕ => term72 n) (SummationFilter.conditional ℕ)

/-- 第 7-2 题级数绝对收敛。 -/
noncomputable def absSeries72 : Prop :=
  Summable (fun n : ℕ => |term72 n|)

end

end awesome_exams.ma127.midterm.y2024_spring.p7
