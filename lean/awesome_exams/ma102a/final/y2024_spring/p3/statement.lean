module

public import awesome_exams.ma102a.final.y2024_spring.p3.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p3

open MeasureTheory

@[expose] public section

/-!
# MA102a 2024 春 期末 第 3 题

题面：

- 3-1：将累次积分
  $$\int_1^2 dx\int_{2-x}^{\sqrt{2x-1}} f(x,y)\,dy$$
  换成其它不同次序的累次积分，其中 $f(x,y)$ 为连续函数；
- 3-2：将依 $z,y,x$（由内到外）次序的累次积分
  $$\int_0^1 dx\int_0^{1-x}dy\int_0^{x+y} f(x,y,z)\,dz$$
  换成依 $x,y,z$（由内到外）次序的累次积分，其中 $f(x,y,z)$ 为连续函数。

形式化约定：

- 所有积分均使用 Mathlib 的区间积分 `∫ x in a..b, ...`；
- 3-1 的结论为
  $$\int_1^2 dx\int_{2-x}^{\sqrt{2x-1}} f(x,y)\,dy
    =\int_0^1 dy\int_{2-y}^2 f(x,y)\,dx
     +\int_1^{\sqrt 3} dy\int_{(y^2+1)/2}^2 f(x,y)\,dx;$$
- 3-2 的结论为
  $$\int_0^1 dx\int_0^{1-x}dy\int_0^{x+y} f(x,y,z)\,dz
    =\int_0^1 dz\int_z^1 dy\int_0^{1-y} f(x,y,z)\,dx
     +\int_0^1 dz\int_0^z dy\int_{z-y}^{1-y} f(x,y,z)\,dx.$$
-/

/-- 3-1：交换二重累次积分的积分次序（仅要求在闭区域 `region31` 上连续）。 -/
abbrev p3_1_stmt : Prop :=
  ∀ f : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) region31 →
    (∫ x in (1 : ℝ)..2, ∫ y in (2 - x)..Real.sqrt (2 * x - 1), f x y)
      = (∫ y in (0 : ℝ)..1, ∫ x in (2 - y)..2, f x y)
        + (∫ y in (1 : ℝ)..Real.sqrt 3, ∫ x in ((y ^ 2 + 1) / 2)..2, f x y)

/-- 3-2：将三重累次积分换成依 $x,y,z$ 次序的累次积分（仅要求在闭区域 `region32` 上连续）。 -/
abbrev p3_2_stmt : Prop :=
  ∀ f : ℝ → ℝ → ℝ → ℝ,
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2) region32 →
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x),
        ∫ z in (0 : ℝ)..(x + y), f x y z)
      = (∫ z in (0 : ℝ)..1, ∫ y in z..1, ∫ x in (0 : ℝ)..(1 - y), f x y z)
        + (∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..z,
            ∫ x in (z - y)..(1 - y), f x y z)

/-- 第 3 题两个小题的合取。 -/
abbrev p3_stmt : Prop :=
  p3_1_stmt ∧ p3_2_stmt

end

end awesome_exams.ma102a.final.y2024_spring.p3
