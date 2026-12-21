module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p7

open MeasureTheory

@[expose] public section

/-!
# MA127 2024 春 期末 第七题的给定对象

题面：向量场
$$F=\left(2xyz+z^2-\frac{z}{x^2}\right)i
  +\left(x^2z-1\right)j
  +\left(x^2y+2xz+\frac1x\right)k,\qquad x>0.$$
判断 $F$ 是否保守，并计算
$\int_C F\cdot dr$，其中 $C$ 为参数曲线
$x=\cos t$、$y=\sin t$、$z=te^{t-1}$，$0\le t\le1$。

这里 `IsPotential7 g` 表示 $g$ 是 $F$ 在定义域 $x>0$ 上的势函数（可微且 $\nabla g=F$）；
`curve7` 为给定曲线；`lineIntegral7` 按第二型曲线积分定义。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 第 7 题的向量场
$F=(2xyz+z^2-\frac{z}{x^2},\ x^2z-1,\ x^2y+2xz+\frac1x)$。 -/
noncomputable def vecF7 (p : P3) : P3 :=
  ![2 * p 0 * p 1 * p 2 + p 2 ^ 2 - p 2 / p 0 ^ 2,
    p 0 ^ 2 * p 2 - 1,
    p 0 ^ 2 * p 1 + 2 * p 0 * p 2 + 1 / p 0]

/-- 函数 $g:\mathbb R^3\to\mathbb R$ 对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial7 (g : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => g (Function.update p i (p i + t))) 0

/-- $g$ 是 $F$ 在定义域 $x>0$ 上的势函数：$g$ 在 $x>0$ 上可微且 $\nabla g=F$。 -/
def IsPotential7 (g : P3 → ℝ) : Prop :=
  (∀ p : P3, 0 < p 0 → DifferentiableAt ℝ g p) ∧
    (∀ p : P3, 0 < p 0 → ∀ i : Fin 3, partial7 g i p = vecF7 p i)

/-- 曲线 $C$ 的参数化
$\gamma(t)=(\cos t,\ \sin t,\ te^{t-1})$。 -/
noncomputable def curve7 (t : ℝ) : P3 :=
  ![Real.cos t, Real.sin t, t * Real.exp (t - 1)]

/-- 沿给定曲线 $C$（$t$ 从 $0$ 到 $1$）的第二型曲线积分
$\int_C F\cdot dr$。 -/
noncomputable def lineIntegral7 : ℝ :=
  ∫ t in (0 : ℝ)..1,
    dot3 (vecF7 (curve7 t)) (fun i : Fin 3 =>
      deriv (fun s : ℝ => curve7 s i) t)

end

end awesome_exams.ma127.final.y2024_spring.p7
