module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p1_1

@[expose] public section

/-!
# 2025 秋 MA117 期中 第 1-1 题（单选）

题面：方程 $x^4 - x - 1 = 0$ 在哪个区间内有一个根？
(A) $(0, 1/2)$，(B) $(1/2, 1)$，(C) $(1, 2)$，(D) $(2, 3)$。

答案：C。

建模与核验：
- 记 $f(x) = x^4 - x - 1$。$f(1) = -1 < 0$，$f(2) = 13 > 0$，由介值定理存在
  $x \in (1, 2)$ 使 $f(x) = 0$。
- 其余区间内无根：在 $(0, 1)$ 上 $x^4 - x = x(x^3 - 1) \le 0$，故 $f(x) < 0$；
  在 $(2, 3)$ 上 $f'(x) = 4x^3 - 1 > 0$ 且 $f(2) = 13 > 0$，故 $f$ 恒正；
  在 $(1, 2)$ 上 $f'$ 先负后正，根唯一。
-/

/-- 第 1-1 题：方程 `x^4 - x - 1 = 0` 在区间 `(1, 2)` 内有根（选项 C）。 -/
abbrev p1_1_stmt : Prop :=
  ∃ x ∈ Set.Ioo (1 : ℝ) 2, x ^ 4 - x - 1 = 0

end

end awesome_exams.ma117.midterm.y2025_fall.p1_1
