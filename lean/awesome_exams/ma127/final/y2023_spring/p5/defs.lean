module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p5

open MeasureTheory

@[expose] public section

/-!
# MA127 2023 春 期末 第五题的给定对象

题面：上半球
$$D=\{(x,y,z): x^2+y^2+z^2\le1,\ z\ge0\}$$
的密度函数为 $\delta(x,y,z)=z$，计算其质心。

用 `Fin 3 → ℝ` 表示 $\mathbb R^3$；`mass5` 为质量
$\iiint_D z\,dV$，`moment5 i` 为关于坐标 $x_i$ 的一阶矩
$\iiint_D x_i z\,dV$，质心坐标按标准定义
$\bar x_i=\text{moment}_i/\text{mass}$。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 上半球区域 $x^2+y^2+z^2\le1,\ z\ge0$。 -/
def hemisphere5 : Set P3 :=
  {p : P3 | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 1 ∧ 0 ≤ p 2}

/-- 上半球体的质量 $M=\iiint_D z\,dV$。 -/
noncomputable def mass5 : ℝ :=
  ∫ p in hemisphere5, p 2

/-- 关于坐标 $i$ 的一阶矩 $\iiint_D x_i z\,dV$。 -/
noncomputable def moment5 (i : Fin 3) : ℝ :=
  ∫ p in hemisphere5, p i * p 2

/-- 质心第 $i$ 个坐标 $\bar x_i=\text{moment}_i/M$。 -/
noncomputable def centroid5 (i : Fin 3) : ℝ :=
  moment5 i / mass5

end

end awesome_exams.ma127.final.y2023_spring.p5
