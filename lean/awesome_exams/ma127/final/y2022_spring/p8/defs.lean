module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p8

open MeasureTheory

@[expose] public section

/-!
# MA127 2022 春 期末 第八题的给定对象

题面：计算曲线积分
$$\oint_C \mathbf F\cdot d\mathbf r,$$
其中
$\mathbf F=(y^2+e^{e^x})\mathbf i+(xy+\cos y)\mathbf j+xz\,\mathbf k$，
$C$ 为柱面 $x^2+y^2=4y$ 与平面 $y=z$ 的交线，
从上方看为逆时针方向。

交线投影到 $xy$ 平面为圆 $x^2+(y-2)^2=4$，从上方看逆时针的参数化为
$$\gamma(\theta)=(2\cos\theta,\ 2+2\sin\theta,\ 2+2\sin\theta),
  \quad \theta\in[0,2\pi].$$
`lineIntegral8` 直接按此参数化定义第二型曲线积分。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 第 8 题的向量场
$\mathbf F(x,y,z)=(y^2+e^{e^x},\,xy+\cos y,\,xz)$。 -/
noncomputable def vecF8 (p : P3) : P3 :=
  ![p 1 ^ 2 + Real.exp (Real.exp (p 0)),
    p 0 * p 1 + Real.cos (p 1),
    p 0 * p 2]

/-- 曲线 $C$ 从上方看逆时针方向的参数化。 -/
noncomputable def curve8 (θ : ℝ) : P3 :=
  ![2 * Real.cos θ, 2 + 2 * Real.sin θ, 2 + 2 * Real.sin θ]

/-- 沿曲线 $C$ 的第二型曲线积分 $\oint_C \mathbf F\cdot d\mathbf r$。 -/
noncomputable def lineIntegral8 : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    dot3 (vecF8 (curve8 θ))
      (fun i : Fin 3 => deriv (fun t : ℝ => curve8 t i) θ)

end

end awesome_exams.ma127.final.y2022_spring.p8
