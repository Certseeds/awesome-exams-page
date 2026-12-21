module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p8

open MeasureTheory

@[expose] public section

/-!
# MA127 2025 春 期末 第八题的给定对象

题面：计算线积分
$$\oint_C\left(\frac{\sin x}{1+x^2}-y\right)dx
 +(x-z+e^{y^2})\,dy
 +(x-y+\ln(1+2z^2))\,dz,$$
其中曲线 $C$ 是圆柱面 $x^2+y^2-2y=0$ 与平面 $x-y+z=2$ 的交线，
从上方观察时逆时针方向为正方向。

交线可参数化为
$\gamma(\theta)=(\cos\theta,\ 1+\sin\theta,\ 3-\cos\theta+\sin\theta)$，
$\theta\in[0,2\pi]$：其投影 $(\cos\theta,1+\sin\theta)$ 沿圆心 $(0,1)$、
半径 $1$ 的圆逆时针绕行一周（$\theta=0$ 处位于最右点 $(1,1)$ 且沿
正 $y$ 方向运动），且 $x-y+z=2$ 恒成立。
`lineIntegral8` 按第二型曲线积分定义
$\int_0^{2\pi}F(\gamma(\theta))\cdot\gamma'(\theta)\,d\theta$。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量标准内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 第 8 题的向量场
$F=(\frac{\sin x}{1+x^2}-y,\ x-z+e^{y^2},\ x-y+\ln(1+2z^2))$。 -/
noncomputable def vecF8 (p : P3) : P3 :=
  ![Real.sin (p 0) / (1 + p 0 ^ 2) - p 1,
    p 0 - p 2 + Real.exp (p 1 ^ 2),
    p 0 - p 1 + Real.log (1 + 2 * p 2 ^ 2)]

/-- 曲线 $C$ 的参数化
$\gamma(\theta)=(\cos\theta,\ 1+\sin\theta,\ 3-\cos\theta+\sin\theta)$。 -/
noncomputable def curve8 (θ : ℝ) : P3 :=
  ![Real.cos θ,
    1 + Real.sin θ,
    3 - Real.cos θ + Real.sin θ]

/-- 圆柱面 $x^2+y^2-2y=0$ 与平面 $x-y+z=2$ 的交线集合 $C$。 -/
def intersectionCurve8 : Set P3 :=
  {p | p 0 ^ 2 + p 1 ^ 2 - 2 * p 1 = 0 ∧ p 0 - p 1 + p 2 = 2}

/-- 沿 $C$ 的正向（从上方看逆时针）第二型曲线积分
$\oint_C P\,dx+Q\,dy+R\,dz$。 -/
noncomputable def lineIntegral8 : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    dot3 (vecF8 (curve8 θ))
      (fun i : Fin 3 => deriv (fun s : ℝ => curve8 s i) θ)

end

end awesome_exams.ma127.final.y2025_spring.p8
