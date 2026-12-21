module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p10

@[expose] public section

/-!
# MA127 2023 秋 期末 第十题的给定对象

题面：计算向量场
$$\mathbf F=yz^2\,\mathbf i+2xz^2\,\mathbf j+xyz\,\mathbf k$$
沿球面 $x^2+y^2+z^2=1$ 与锥面 $z=\sqrt{x^2+y^2}$ 的交线，
按从上方看绕 $z$ 轴逆时针方向行进的环量。

用 `Fin 3 → ℝ` 的坐标 `0,1,2` 表示 $(x,y,z)$。
两曲面交线为平面 $z=1/\sqrt2$ 上半径 $1/\sqrt2$ 的圆：
$x^2+y^2=1/2$、$z=1/\sqrt2$。
`curve10 θ = (cosθ/√2, sinθ/√2, 1/√2)` 在 $\theta:0\to2\pi$
时从上方看为绕 $z$ 轴的逆时针方向。
`circulation10` 为沿该参数曲线的第二型曲线积分
$\oint_C \mathbf F\cdot d\mathbf r$。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量标准内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 第 10 题的向量场
$\mathbf F=(yz^2,\ 2xz^2,\ xyz)$。 -/
noncomputable def vecF10 (p : P3) : P3 :=
  ![p 1 * p 2 ^ 2,
    2 * p 0 * p 2 ^ 2,
    p 0 * p 1 * p 2]

/-- 球面 $x^2+y^2+z^2=1$ 与锥面 $z=\sqrt{x^2+y^2}$ 的交线集合。 -/
def intersectionCurve10 : Set P3 :=
  {p : P3 | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 ∧ p 2 = Real.sqrt (p 0 ^ 2 + p 1 ^ 2)}

/-- 交线圆的半径与高度 $1/\sqrt2$。 -/
noncomputable def unitRoot10 : ℝ :=
  1 / Real.sqrt 2

/-- 交线圆从上方看逆时针方向的参数化
$\mathbf r(\theta)=(\cos\theta/\sqrt2,\ \sin\theta/\sqrt2,\ 1/\sqrt2)$。 -/
noncomputable def curve10 (θ : ℝ) : P3 :=
  ![unitRoot10 * Real.cos θ,
    unitRoot10 * Real.sin θ,
    unitRoot10]

/-- 第 10 题的环量 $\oint_C \mathbf F\cdot d\mathbf r$。 -/
noncomputable def circulation10 : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    dot3 (vecF10 (curve10 θ))
      (fun i : Fin 3 => deriv (fun s : ℝ => curve10 s i) θ)

end

end awesome_exams.ma127.final.y2023_fall.p10
