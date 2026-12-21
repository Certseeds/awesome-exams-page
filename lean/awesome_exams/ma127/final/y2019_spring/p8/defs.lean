module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p8

open MeasureTheory

@[expose] public section

/-!
# MA127 2019 春 期末 第 8 题（质心）的给定对象

第一卦限中由平面 $y=0$、$z=0$（及第一卦限的 $x=0$）与曲面
$z=4-x^2$、$x=y^2$ 围成的立体：
$$D=\{(x,y,z):0\le x\le2,\ 0\le y\le\sqrt x,\
  0\le z\le4-x^2\}.$$
密度函数 $\delta(x,y,z)=xy$。质量与力矩（关于 $yz$、$xz$、$xy$ 平面）为
$$M=\iiint_D xy\,dV,\quad
  M_{yz}=\iiint_D x\cdot xy\,dV,\quad
  M_{xz}=\iiint_D y\cdot xy\,dV,\quad
  M_{xy}=\iiint_D z\cdot xy\,dV,$$
质心 $(\bar x,\bar y,\bar z)=(M_{yz}/M,\ M_{xz}/M,\ M_{xy}/M)$。
-/

/-- 三维点 $(x,y,z)$，坐标分别取 `p.1.1`, `p.1.2`, `p.2`。 -/
abbrev Point8 := (ℝ × ℝ) × ℝ

/-- 第 8 题的立体区域 $D$。 -/
def region8 : Set Point8 :=
  {p | 0 ≤ p.1.1 ∧ p.1.1 ≤ 2 ∧
    0 ≤ p.1.2 ∧ p.1.2 ≤ Real.sqrt p.1.1 ∧
    0 ≤ p.2 ∧ p.2 ≤ 4 - (p.1.1) ^ 2}

/-- 第 8 题的密度函数 $\delta(x,y,z)=xy$。 -/
def density8 (p : Point8) : ℝ :=
  p.1.1 * p.1.2

/-- 第 8 题立体的质量 $M=\iiint_D xy\,dV$。 -/
noncomputable def mass8 : ℝ :=
  ∫ p in region8, density8 p

/-- 关于 $yz$ 平面的力矩 $M_{yz}=\iiint_D x\cdot xy\,dV$。 -/
noncomputable def momentYZ8 : ℝ :=
  ∫ p in region8, p.1.1 * density8 p

/-- 关于 $xz$ 平面的力矩 $M_{xz}=\iiint_D y\cdot xy\,dV$。 -/
noncomputable def momentXZ8 : ℝ :=
  ∫ p in region8, p.1.2 * density8 p

/-- 关于 $xy$ 平面的力矩 $M_{xy}=\iiint_D z\cdot xy\,dV$。 -/
noncomputable def momentXY8 : ℝ :=
  ∫ p in region8, p.2 * density8 p

/-- 质心的 $x$ 坐标 $\bar x=M_{yz}/M$。 -/
noncomputable def centerX8 : ℝ :=
  momentYZ8 / mass8

/-- 质心的 $y$ 坐标 $\bar y=M_{xz}/M$。 -/
noncomputable def centerY8 : ℝ :=
  momentXZ8 / mass8

/-- 质心的 $z$ 坐标 $\bar z=M_{xy}/M$。 -/
noncomputable def centerZ8 : ℝ :=
  momentXY8 / mass8

end

end awesome_exams.ma127.final.y2019_spring.p8
