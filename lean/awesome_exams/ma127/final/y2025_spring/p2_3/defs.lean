module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p2_3

@[expose] public section

/-!
# MA127 2025 春 期末 填空题 2-3 的给定对象

题面：函数 $f(x,y,z)=x^2e^y+\cos(y^2+z^2)$ 在点 $(1,0,0)$ 处的
最大方向导数。这里方向导数按单位方向 $u$ 的一元切片导数定义，
`MaxDirectionalDerivative23 m` 表示 $m$ 是所有单位方向方向导数中的最大值
（存在单位方向取到 $m$ 且其他单位方向不超过它）。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量标准内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 题设函数 $f(x,y,z)=x^2e^y+\cos(y^2+z^2)$。 -/
noncomputable def f23 (p : P3) : ℝ :=
  p 0 ^ 2 * Real.exp (p 1) + Real.cos (p 1 ^ 2 + p 2 ^ 2)

/-- 题面给定点 $P=(1,0,0)$。 -/
def point23 : P3 :=
  ![1, 0, 0]

/-- 沿方向 $u$ 的方向导数
$\left.\frac{d}{dt}\right|_{t=0}f(P+tu)$。 -/
noncomputable def dirDeriv23 (u : P3) : ℝ :=
  deriv (fun t : ℝ => f23 (fun i : Fin 3 => point23 i + t * u i)) 0

/-- $u$ 是单位方向向量。 -/
def IsUnitDir23 (u : P3) : Prop :=
  dot3 u u = 1

/-- 数值 `m` 是 $f$ 在 $P$ 处的最大方向导数。 -/
def MaxDirectionalDerivative23 (m : ℝ) : Prop :=
  ∃ u : P3, IsUnitDir23 u ∧ dirDeriv23 u = m ∧
    ∀ v : P3, IsUnitDir23 v → dirDeriv23 v ≤ m

end

end awesome_exams.ma127.final.y2025_spring.p2_3
