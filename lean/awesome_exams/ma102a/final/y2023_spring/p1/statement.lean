module

public import awesome_exams.ma102a.final.y2023_spring.p1.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p1

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA102a 2023 春 期末 第 1 题

原题面：

- 1-1：设 $f(x,y,z)=x^3y+xy^3+z^2$，$r$ 是一条光滑曲线，其参数方程为
  $r=(a\cos t,a\sin t,bt)$，$a>0,b>0,0\le t\le2\pi$。写出 $f$ 于 $r$ 上参数
  $t=\pi/4$ 的点处沿 $r$ 切线方向（参数 $t$ 增加方向）的方向导数。
- 1-2：计算曲线积分 $\int_L\sqrt{x^2+y^2}\,ds$，其中曲线 $L$ 为
  $x=a(\cos t+t\sin t),y=a(\sin t-t\cos t),0\le t\le2\pi,a>0$。

形式化约定：

- 1-1 中方向导数沿单位切向量计算；结果为
  $\frac{\pi b^2}{2\sqrt{a^2+b^2}}$。
- 1-2 中第一型曲线积分用参数化公式
  $\int_L \varphi\,ds=\int_0^{2\pi}\varphi(r(t))\lVert r'(t)\rVert\,dt$ 定义；
  结果为 $\frac{a^2}{3}\bigl((1+4\pi^2)^{3/2}-1\bigr)$。
- `p1_stmt` 为两个小题结论的合取。
-/

/-- 1-1：在 $t=\pi/4$ 的点处沿参数增加方向单位切向量的方向导数。 -/
abbrev p1_1_stmt : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    dirDeriv f11 (r11 a b (Real.pi / 4))
      (unitVector (r11Tangent a b (Real.pi / 4))) =
      Real.pi * b ^ 2 / (2 * Real.sqrt (a ^ 2 + b ^ 2))

/-- 1-2：曲线积分 $\int_L\sqrt{x^2+y^2}\,ds$ 的精确值。 -/
abbrev p1_2_stmt : Prop :=
  ∀ a : ℝ, 0 < a →
    lineIntegral12 a =
      a ^ 2 / 3 * ((1 + (2 * Real.pi) ^ 2) ^ (3 / 2 : ℝ) - 1)

/-- 第 1 题：两个小题的结论同时成立。 -/
abbrev p1_stmt : Prop :=
  p1_1_stmt ∧ p1_2_stmt

end

end awesome_exams.ma102a.final.y2023_spring.p1
