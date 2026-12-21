module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p9

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）9 的给定对象

区域 $\Omega$：上方由曲面 $z=\sqrt r$、侧面由柱面 $r=4$、下方由
$xy$ 平面（$z=0$）围成的立体，其中 $r=\sqrt{x^2+y^2}$。

这里用 `Fin 3 → ℝ` 的坐标 `0,1,2` 表示 $(x,y,z)$，直接由三维不等式
$$0\le z\le\sqrt{\sqrt{x^2+y^2}},\qquad x^2+y^2\le16$$
定义三维区域 `region9`，并直接以三维 Lebesgue 积分定义体积与一阶矩，
从而定义重心坐标
$$\bar x=\frac{\iiint_\Omega x\,dV}{V},\quad
\bar y=\frac{\iiint_\Omega y\,dV}{V},\quad
\bar z=\frac{\iiint_\Omega z\,dV}{V}.$$
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 立体区域 $\Omega=\{(x,y,z):0\le z\le\sqrt{\sqrt{x^2+y^2}},\ x^2+y^2\le16\}$。 -/
def region9 : Set P3 :=
  {p : P3 |
    0 ≤ p 2 ∧
      p 2 ≤ Real.sqrt (Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ∧
      p 0 ^ 2 + p 1 ^ 2 ≤ 16}

/-- 立体的体积 $V=\iiint_\Omega dV$。 -/
noncomputable def volume9 : ℝ :=
  ∫ _p in region9, (1 : ℝ)

/-- 关于 $yz$ 平面的一阶矩 $\iiint_\Omega x\,dV$。 -/
noncomputable def momentX9 : ℝ :=
  ∫ p in region9, p 0

/-- 关于 $xz$ 平面的一阶矩 $\iiint_\Omega y\,dV$。 -/
noncomputable def momentY9 : ℝ :=
  ∫ p in region9, p 1

/-- 关于 $xy$ 平面的一阶矩 $\iiint_\Omega z\,dV$。 -/
noncomputable def momentZ9 : ℝ :=
  ∫ p in region9, p 2

/-- 立体的重心坐标 $(\bar x,\bar y,\bar z)$。 -/
noncomputable def centroid9 : ℝ × ℝ × ℝ :=
  (momentX9 / volume9, momentY9 / volume9, momentZ9 / volume9)

end

end awesome_exams.ma127.final.y2020_spring_2.p9
