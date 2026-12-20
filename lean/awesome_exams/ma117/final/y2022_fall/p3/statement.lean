module

public import awesome_exams.ma117.final.y2022_fall.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p3

@[expose] public section

/-!
# MA117 2022 秋 期末 第 3 题（计算题）

原题面：求解一阶线性微分方程
$$xy'+2y=x^2+1,\qquad x>0.$$

答案（通解）：
$$y(x)=\frac{x^2}4+\frac12+\frac{C}{x^2},\qquad C\in\mathbb R.$$

命题 `p3_stmt` 断言：函数 $y:\mathbb R\to\mathbb R$ 在 $(0,+\infty)$ 上可导且
满足该微分方程，当且仅当存在常数 $C\in\mathbb R$，使得对所有 $x>0$ 有
$y(x)=\frac{x^2}4+\frac12+\frac{C}{x^2}$。

说明：`IsSolution3 y` 要求在每一点 $x>0$ 处 `DifferentiableAt` 且方程成立；
右端给出精确通解参数化。由积分因子 $x^2$ 可得
$(x^2y-\frac{x^4}4-\frac{x^2}2)'=0$（$x>0$），在连通区间 $(0,+\infty)$ 上
为常数，故常数 $C$ 全局一致。
-/

/-- 第 3 题：一阶线性方程 $xy'+2y=x^2+1$（$x>0$）的通解为
$y=\frac{x^2}4+\frac12+\frac{C}{x^2}$。 -/
abbrev p3_stmt : Prop :=
  ∀ y : ℝ → ℝ,
    IsSolution3 y ↔ ∃ C : ℝ, ∀ x : ℝ, 0 < x → y x = sol3 C x

end

end awesome_exams.ma117.final.y2022_fall.p3
