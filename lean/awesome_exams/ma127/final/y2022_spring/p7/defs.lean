module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p7

open MeasureTheory

@[expose] public section

/-!
# MA127 2022 春 期末 第七题的给定对象

题面：求区域
$$D=\{(x,y,z)\mid \sqrt{x^2+y^2}\le z\le\sqrt{1-x^2-y^2}\}$$
的形心（质心）。

这里用 `Fin 3 → ℝ` 的坐标 `0,1,2` 表示 $(x,y,z)$，
积分是关于三维 Lebesgue 测度的集合积分。形心坐标按标准定义
$$\bar x_i=\frac{\iiint_D x_i\,dV}{\iiint_D dV}.$$
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 第七题的区域 $D$。 -/
noncomputable def region7 : Set P3 :=
  {p | Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≤ p 2 ∧
      p 2 ≤ Real.sqrt (1 - p 0 ^ 2 - p 1 ^ 2)}

/-- 区域 $D$ 的体积。 -/
noncomputable def volume7 : ℝ :=
  ∫ _ in region7, (1 : ℝ)

/-- 区域 $D$ 关于坐标 $i$ 的一阶矩。 -/
noncomputable def moment7 (i : Fin 3) : ℝ :=
  ∫ p in region7, p i

/-- 区域 $D$ 形心的第 $i$ 个坐标。 -/
noncomputable def centroid7 (i : Fin 3) : ℝ :=
  moment7 i / volume7

end

end awesome_exams.ma127.final.y2022_spring.p7
