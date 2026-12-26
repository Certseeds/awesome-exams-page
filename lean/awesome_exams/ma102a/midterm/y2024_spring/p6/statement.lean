module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p6

@[expose] public section

/-!
# MA102a 2024 春 期中 第六题

题面：

椭球面 $\frac{x^{2}}{a^{2}}+\frac{y^{2}}{b^{2}}+\frac{z^{2}}{c^{2}}=1,(a, b, c>0)$,
过点 $(1,1,2)$, 且该点处的切平面为 $4 x+2 y+3 z=12$, 求 $a, b, c$ 的值。

参考结果：$a=\sqrt{3},\ b=\sqrt{6},\ c=2\sqrt{2}$。

其中三元组的三个分量 `p.1`、`p.2.1`、`p.2.2` 分别表示坐标 $x$、$y$、$z$；
切平面由隐式曲面 $F(x,y,z)=\frac{x^2}{a^2}+\frac{y^2}{b^2}+\frac{z^2}{c^2}-1=0$
在点 $(1,1,2)$ 处的梯度给出。
-/

/-- 第六题：在 $a,b,c>0$ 下，椭球面过 $(1,1,2)$ 且该点切平面恰为
$4x+2y+3z=12$ 当且仅当 $a=\sqrt{3}, b=\sqrt{6}, c=2\sqrt{2}$。 -/
abbrev p6_stmt : Prop :=
  ∀ a b c : ℝ,
    (0 < a ∧ 0 < b ∧ 0 < c ∧
      1 ^ 2 / a ^ 2 + 1 ^ 2 / b ^ 2 + 2 ^ 2 / c ^ 2 = 1 ∧
      {p : ℝ × ℝ × ℝ |
          (2 * 1 / a ^ 2) * (p.1 - 1) +
            (2 * 1 / b ^ 2) * (p.2.1 - 1) +
            (2 * 2 / c ^ 2) * (p.2.2 - 2) = 0} =
        {p : ℝ × ℝ × ℝ | 4 * p.1 + 2 * p.2.1 + 3 * p.2.2 = 12}) ↔
      (a = Real.sqrt 3 ∧ b = Real.sqrt 6 ∧ c = 2 * Real.sqrt 2)

end

end awesome_exams.ma102a.midterm.y2024_spring.p6
