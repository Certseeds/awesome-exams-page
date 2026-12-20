module

public import awesome_exams.ma117.final.y2021_fall.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p1_3

@[expose] public section

/-!
# MA117 2021 秋 期末 第 1-3 题（选择题）

原题面：设函数 $f(x)$ 在 $x=x_0$ 处存在三阶导数，且
$f'(x_0)=f''(x_0)=0$，$f^{(3)}(x_0)>0$，则
(A) $f(x)$ 在 $x_0$ 处取得极小值；
(B) $f(x)$ 在 $x_0$ 处取得极大值；
(C) $f(x)$ 在 $x_0$ 处没有极值；
(D) (A)(B)(C) 都不正确。

正确选项：(C) 在 $x_0$ 处没有极值。

命题 `p1_3_stmt` 断言：若 $f$ 在 $x_0$ 处三阶可导
（`HasThirdDerivAt3 f x0 c`，其中 `c` 即 $f^{(3)}(x_0)$），
$c>0$，$f'(x_0)=0$，$f''(x_0)=0$，则 $x_0$ 既非局部极小点也非局部极大点。
-/

/-- 第 1-3 题：若 $f'(x_0)=f''(x_0)=0$ 且 $f^{(3)}(x_0)>0$，
则 $x_0$ 不是 $f$ 的局部极值点（对应选项 (C)）。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (x0 c : ℝ),
    HasThirdDerivAt3 f x0 c →
    0 < c →
    deriv f x0 = 0 →
    deriv (deriv f) x0 = 0 →
    ¬ IsLocalMin f x0 ∧ ¬ IsLocalMax f x0

end

end awesome_exams.ma117.final.y2021_fall.p1_3
