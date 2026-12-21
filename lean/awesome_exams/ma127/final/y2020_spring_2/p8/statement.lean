module

public import awesome_exams.ma127.final.y2020_spring_2.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p8

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）8（解答题）

原题面：求 $f(x,y)=4xy^2-x^2y^2-xy^3$ 在闭三角形区域（顶点
$(0,0),(0,6),(6,0)$）上的绝对最大值与最小值。

计算：$f=xy^2(4-x-y)$。区域内部驻点满足
$f_x=y^2(4-2x-y)=0$、$f_y=xy(8-2x-3y)=0$，在 $x,y>0$ 时解得
$(x,y)=(1,2)$，$f(1,2)=4$。

边界：
- $x=0$ 或 $y=0$ 上 $f=0$；
- 斜边 $x+y=6$ 上 $f=-2xy^2=-2(6-y)y^2$（$0\le y\le6$），在 $y=4$
  （$x=2$）处取最小值 $-64$，端点取 $0$。

因此绝对最大值为 $4$（在 $(1,2)$ 取得），绝对最小值为 $-64$
（在 $(2,4)$ 取得）。

本命题断言在区域上有 $f\le4$ 与 $f\ge-64$，且两值均可取到。
-/

/-- 第 8 题：$f$ 在闭三角形区域上的绝对最大值 $4$、绝对最小值 $-64$。 -/
abbrev p8_stmt : Prop :=
  (∀ p ∈ region8, f8 p ≤ 4) ∧
    (∃ p ∈ region8, f8 p = 4) ∧
      (∀ p ∈ region8, (-64 : ℝ) ≤ f8 p) ∧
        (∃ p ∈ region8, f8 p = -64)

end

end awesome_exams.ma127.final.y2020_spring_2.p8
