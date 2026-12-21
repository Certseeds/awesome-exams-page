module

public import awesome_exams.ma127.final.y2020_spring_2.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p2_3

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）2-3（选择题）

原题面：若 $f(x+y,x-y)=x^{2}-y^{2}$，则
$\frac{\partial f(x,y)}{\partial x}+\frac{\partial f(x,y)}{\partial y}=$
(A) $2x-2y$，(B) $2x+2y$，(C) $x-y$，(D) $x+y$。

口径说明：题面第一式中 $x,y$ 是用于定义 $f$ 的复合变量；最后所求的
偏导数是函数 $f$ 对其自身的两个自变量在点 $(x,y)$ 处的偏导数。令
$u=x+y,\ v=x-y$，则 $x=(u+v)/2,\ y=(u-v)/2$，从而
$$f(u,v)=x^{2}-y^{2}=(x+y)(x-y)=uv.$$
故 $\partial_x f(x,y)=y,\ \partial_y f(x,y)=x$，两者之和为 $x+y$，
正确选项为 (D)。

本命题对任意满足该恒等式的 $f$ 断言上述偏导数之和恒等于 $x+y$。
-/

/-- 2-3：在 $f(x+y,x-y)=x^2-y^2$ 下，
$\partial_x f(x,y)+\partial_y f(x,y)=x+y$（选项 (D)）。 -/
abbrev p2_3_stmt : Prop :=
  ∀ f : ℝ → ℝ → ℝ,
    (∀ x y : ℝ, f (x + y) (x - y) = x ^ 2 - y ^ 2) →
    ∀ x y : ℝ, partialX f x y + partialY f x y = x + y

end

end awesome_exams.ma127.final.y2020_spring_2.p2_3
