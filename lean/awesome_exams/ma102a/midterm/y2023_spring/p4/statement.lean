module

public import awesome_exams.ma102a.midterm.y2023_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p4

open MeasureTheory

@[expose] public section

/-!
# MA102a 2023 春 期中 第四题

原题面：设平面点集 $D=\{(x,y)\mid y^2\le x\le 2-y,\ 0\le y\le 1\}$，
求 $D$ 绕 $x$ 轴旋转一周形成的空间旋转体 $\Omega$ 的体积与表面积。

参考结果：
- 体积：对 $0\le x\le1$ 截面圆盘半径为 $\sqrt x$，对 $1\le x\le2$ 半径为 $2-x$，故
  $V=\pi\int_0^1 x\,dx+\pi\int_1^2(2-x)^2\,dx=\pi(\frac12+\frac13)=\frac{5\pi}{6}$；
  亦可用柱壳法 $V=2\pi\int_0^1 y(2-y-y^2)\,dy$ 核对。
- 表面积：第一段 $S_1=2\pi\int_0^1 t\sqrt{4t^2+1}\,dt=\frac{\pi}{6}(5\sqrt5-1)$，
  第二段 $S_2=2\pi\int_0^1 t\sqrt2\,dt=\pi\sqrt2$，
  合计 $S=\frac{\pi(5\sqrt5+6\sqrt2-1)}{6}$。
  体积用 `MeasureTheory.volume` 在 `omega4` 上的三维 Lebesgue 测度刻画；
  表面积用旋转曲面第一型曲面积分的 Fubini 化简积分 `surfAreaTotal` 刻画。
-/

/-- 第四题体积：$V(\Omega)=\dfrac{5\pi}{6}$。 -/
abbrev p4_1_stmt : Prop :=
  MeasureTheory.volume omega4 = ENNReal.ofReal (5 * Real.pi / 6)

/-- 第四题表面积：$S=\dfrac{\pi(5\sqrt5+6\sqrt2-1)}{6}$。 -/
abbrev p4_2_stmt : Prop :=
  surfAreaTotal = Real.pi * (5 * Real.sqrt 5 + 6 * Real.sqrt 2 - 1) / 6

/-- 第四题总命题：体积与表面积的合取。 -/
abbrev p4_stmt : Prop :=
  p4_1_stmt ∧ p4_2_stmt

end

end awesome_exams.ma102a.midterm.y2023_spring.p4
