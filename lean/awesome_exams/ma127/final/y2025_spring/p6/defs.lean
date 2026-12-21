module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p6

open MeasureTheory

@[expose] public section

/-!
# MA127 2025 春 期末 第六题的给定对象

题面：求区域
$$D=\{(x,y,z)\mid x^2+y^2\le z\le1\}$$
的形心。用 `Fin 3 → ℝ` 的坐标 `0,1,2` 表示 $(x,y,z)$，
`region6` 由上下曲面不等式直接定义；`mass6` 为体积
$\iiint_D 1\,dV$，`moment6 i` 为坐标 $x_i$ 的一阶矩
$\iiint_D x_i\,dV$，`centroid6 i` 为形心坐标
$\text{moment}_i/\text{mass}$。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 闭区域 $D=\{(x,y,z)\mid x^2+y^2\le z\le1\}$。 -/
def region6 : Set P3 :=
  {p : P3 | p 0 ^ 2 + p 1 ^ 2 ≤ p 2 ∧ p 2 ≤ 1}

/-- 区域体积 $M=\iiint_D 1\,dV$。 -/
noncomputable def mass6 : ℝ :=
  ∫ _ in region6, (1 : ℝ)

/-- 关于坐标 $i$ 的一阶矩 $\iiint_D x_i\,dV$。 -/
noncomputable def moment6 (i : Fin 3) : ℝ :=
  ∫ p in region6, p i

/-- 形心第 $i$ 个坐标 $\bar x_i=\text{moment}_i/M$。 -/
noncomputable def centroid6 (i : Fin 3) : ℝ :=
  moment6 i / mass6

end

end awesome_exams.ma127.final.y2025_spring.p6
