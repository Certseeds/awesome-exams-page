module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_1

@[expose] public section

/-!
# MA127 2021 春 期中 选择题 1-1

原题面：设 $f$ 可微，且 $z=z(x,y)$ 由 $f(x-az,\ y-bz)=0$ 确定，则
$a \frac{\partial z}{\partial x}+b \frac{\partial z}{\partial y}=$
(A) $1$；(B) $-1$；(C) $a$；(D) $b$。

答案：**(A)**。令 $u=x-az$、$v=y-bz$，对 $f(u,v)=0$ 关于 $x$、$y$
分别求偏导得
$$(a f_u+b f_v) z_x=f_u,\qquad (a f_u+b f_v) z_y=f_v,$$
当 $a f_u+b f_v\ne0$ 时，
$a z_x+b z_y=\dfrac{a f_u+b f_v}{a f_u+b f_v}=1$。

形式化约定：
- 二元函数定义域用乘积类型 `ℝ × ℝ`；`fderiv` 沿
  $(1,0)$、$(0,1)$ 作用即对应偏导数 $f_u,f_v,z_x,z_y$；
- 题设“由方程确定”写成恒等式
  $f(x'-a z(x',y'),\ y'-b z(x',y'))=0$ 与相应可微性假设；
- 命题直接断言结论 $a z_x+b z_y=1$（正确选项 (A)）。
-/

/-- 第 1-1 题（正确选项 A）：由 $f(x-az,y-bz)=0$ 确定的隐函数满足
$a z_x+b z_y=1$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (f : ℝ × ℝ → ℝ) (a b : ℝ) (z : ℝ × ℝ → ℝ) (x y : ℝ),
    (∀ x' y' : ℝ, f (x' - a * z (x', y'), y' - b * z (x', y')) = 0) →
    (∀ x' y' : ℝ,
      DifferentiableAt ℝ f (x' - a * z (x', y'), y' - b * z (x', y')) ∧
        DifferentiableAt ℝ z (x', y')) →
    a * fderiv ℝ f (x - a * z (x, y), y - b * z (x, y)) (1, 0) +
      b * fderiv ℝ f (x - a * z (x, y), y - b * z (x, y)) (0, 1) ≠ 0 →
    a * fderiv ℝ z (x, y) (1, 0) + b * fderiv ℝ z (x, y) (0, 1) = 1

end

end awesome_exams.ma127.midterm.y2021_spring.p1_1
