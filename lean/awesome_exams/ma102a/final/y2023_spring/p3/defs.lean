module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p3

open MeasureTheory

@[expose] public section

/-!
# MA102a 2023 春 期末 第 3 题的给定对象

题面：计算 $\iiint_\Omega z\,dx\,dy\,dz$，其中 $\Omega$ 为 $\mathbb{R}^3$ 中由球面
$x^2+y^2+z^2=a^2$（$a>0$）与锥面 $z=\sqrt{x^2+y^2}$ 围成的立体。

按通常理解，$\Omega$ 取球内位于锥面之上的部分：
$$x^2+y^2+z^2\le a^2,\qquad z\ge\sqrt{x^2+y^2}.$$
记 $\mathbb{R}^3$ 中的点为 $(x,y,z)$，对应 `P3` 中坐标 `0,1,2`；
`P3` 上取有限维乘积 Lebesgue 测度（即三个一维 Lebesgue 测度之积）。
本题的三重积分直接用该测度在集合 `region3 a` 上的 Bochner/Lebesgue 集合积分
$$\iiint_\Omega z\,dx\,dy\,dz=\int_{\text{region}_3(a)} z\,d\mu$$
定义。计算时可通过 Fubini 定理与柱坐标/圆盘面积定理严格化为迭代积分。
-/

/-- $\mathbb{R}^3$ 中的点（坐标按 `0,1,2` 取值，即 $x,y,z$）。 -/
abbrev P3 := Fin 3 → ℝ

/-- 题中由球面与锥面围成、取球内锥面之上的区域 $\Omega$。 -/
noncomputable def region3 (a : ℝ) : Set P3 :=
  {p |
    (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 ≤ a ^ 2 ∧
      Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) ≤ p 2}

/-- 第 3 题的三重积分
$\iiint_{\Omega} z\,dx\,dy\,dz=\int_{p\in\mathrm{region}_3(a)} p_2\,d\mu$。 -/
noncomputable def tripleIntegral3 (a : ℝ) : ℝ :=
  ∫ p in region3 a, p 2

end

end awesome_exams.ma102a.final.y2023_spring.p3
