module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p1_1

@[expose] public section

/-!
# MA127 2025 春 期末 选择题 1-1 的给定对象

题面：向量场
$$F=\langle xy^2,\ y e^z,\ x\ln(1+z^2)\rangle$$
在点 $(1,1,0)$ 处的散度。这里用 `Fin 3 → ℝ` 的坐标 `0,1,2` 表示 $(x,y,z)$，
各分量的偏导数用一元切片 `deriv` 定义，散度为三个偏导数之和。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 第 1-1 题的向量场
$F=(xy^2,\ y e^z,\ x\ln(1+z^2))$。 -/
noncomputable def vecF11 (p : P3) : P3 :=
  ![p 0 * p 1 ^ 2,
    p 1 * Real.exp (p 2),
    p 0 * Real.log (1 + p 2 ^ 2)]

/-- 函数 $g:\mathbb R^3\to\mathbb R$ 对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial11 (g : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => g (Function.update p i (p i + t))) 0

/-- 向量场 $F$ 的散度 $\nabla\cdot F$。 -/
noncomputable def divF11 (p : P3) : ℝ :=
  ∑ i : Fin 3, partial11 (fun q : P3 => vecF11 q i) i p

/-- 题面给定点 $P=(1,1,0)$。 -/
def point11 : P3 :=
  ![1, 1, 0]

end

end awesome_exams.ma127.final.y2025_spring.p1_1
