module

public import awesome_exams.ma117.final.y2022_fall.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_1

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-1 题（选择题）

原题面：若 $f(x)=\dfrac{ax+b}{x^2-1}$ 在 $x=3$ 处取得极值 $1$，则
(A) $a=3, b=-1$，(B) $a=4, b=-4$，(C) $a=5, b=-7$，
(D) $a=6, b=-10$。

正确选项：(D) $a=6,\ b=-10$。

命题 `p1_1_stmt` 断言：对任意实数 $a,b$，$f_{a,b}(3)=1$ 且 $3$ 为
$f_{a,b}$ 的局部极值点，当且仅当 $a=6$ 且 $b=-10$。

说明：
- 必要性：在 $x=3$ 附近 $f_{a,b}$ 可导（分母 $3^2-1=8\ne0$），由 Fermat 定理，
  $3$ 为局部极值点推出 $f_{a,b}'(3)=0$；于是由 $f_{a,b}(3)=1$ 与
  $f_{a,b}'(3)=0$ 唯一确定 $a=6, b=-10$。
- 充分性：当 $a=6,b=-10$ 时，$f_{a,b}(3)=1$ 且在邻域 $(1,+\infty)$ 上
  $1-f_{a,b}(x)=\frac{(x-3)^2}{x^2-1}\ge0$，故 $x=3$ 确为局部极大值点
  （极大值为 $1$）。
-/

/-- 第 1-1 题：$f(x)=\frac{ax+b}{x^2-1}$ 在 $x=3$ 处取得极值 $1$，
当且仅当 $a=6,\ b=-10$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ a b : ℝ, HasLocalExtremeOfOneAt1_1 a b ↔ a = 6 ∧ b = -10

end

end awesome_exams.ma117.final.y2022_fall.p1_1
