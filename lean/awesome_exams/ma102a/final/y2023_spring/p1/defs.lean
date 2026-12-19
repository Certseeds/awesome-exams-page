module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p1

@[expose] public section

/-!
# MA102a 2023 春 期末 第 1 题（1-1、1-2）的给定对象

- 1-1：函数 $f(x,y,z)=x^3y+xy^3+z^2$ 与螺旋线
  $r(t)=(a\cos t,a\sin t,bt)$（$a>0,b>0,0\le t\le2\pi$），
  以及沿参数增加方向的单位切向量与方向导数。
- 1-2：曲线 $x=a(\cos t+t\sin t)$，$y=a(\sin t-t\cos t)$（$0\le t\le 2\pi,a>0$）
  上的第一型曲线积分。
-/

/-- $\mathbb{R}^3$ 中的点（按坐标 `0,1,2` 取值）。 -/
abbrev P3 := Fin 3 → ℝ

/-- 1-1 中的函数 $f(x,y,z)=x^3y+xy^3+z^2$。 -/
def f11 (p : P3) : ℝ :=
  (p 0) ^ 3 * p 1 + p 0 * (p 1) ^ 3 + (p 2) ^ 2

/-- 1-1 中的螺旋线参数方程 $r(t)=(a\cos t,a\sin t,bt)$。 -/
noncomputable def r11 (a b t : ℝ) : P3 :=
  ![
    a * Real.cos t,
    a * Real.sin t,
    b * t
  ]

/-- 螺旋线在参数 $t$ 处的切向量，按分量取参数导数。 -/
noncomputable def r11Tangent (a b t : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => r11 a b s i) t

/-- $\mathbb{R}^3$ 中向量的欧氏范数。 -/
noncomputable def norm3 (v : P3) : ℝ :=
  Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)

/-- 沿非零切向量的单位方向向量。 -/
noncomputable def unitVector (v : P3) : P3 :=
  (1 / norm3 v) • v

/-- 函数 $f$ 在点 $p$ 沿单位方向 $u$ 的方向导数（射线参数导数）。 -/
noncomputable def dirDeriv (f : P3 → ℝ) (p u : P3) : ℝ :=
  deriv (fun s : ℝ => f (p + s • u)) 0

/-- 1-2 中的曲线坐标 $x(t)=a(\cos t+t\sin t)$。 -/
noncomputable def x12 (a t : ℝ) : ℝ :=
  a * (Real.cos t + t * Real.sin t)

/-- 1-2 中的曲线坐标 $y(t)=a(\sin t-t\cos t)$。 -/
noncomputable def y12 (a t : ℝ) : ℝ :=
  a * (Real.sin t - t * Real.cos t)

/-- 1-2 中参数曲线的速率 $\sqrt{(x')^2+(y')^2}$。 -/
noncomputable def speed12 (a t : ℝ) : ℝ :=
  Real.sqrt
    ((deriv (fun s : ℝ => x12 a s) t) ^ 2 +
      (deriv (fun s : ℝ => y12 a s) t) ^ 2)

/-- 1-2 中曲线 $L$ 上的第一型曲线积分
$\int_L\sqrt{x^2+y^2}\,ds$，按参数化 $t\in[0,2\pi]$ 定义。 -/
noncomputable def lineIntegral12 (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi),
    Real.sqrt ((x12 a t) ^ 2 + (y12 a t) ^ 2) * speed12 a t

end

end awesome_exams.ma102a.final.y2023_spring.p1
