module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p10

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2019 春 期末 第 10 题（全微分与曲线积分）的给定对象

考察微分形式
$$e^x\ln y\,dx+\left(\frac{e^x}{y}+\sin z\right)dy+y\cos z\,dz,$$
即向量场 $(P,Q,R)$ 取
$$P=e^x\ln y,\qquad Q=\frac{e^x}{y}+\sin z,\qquad R=y\cos z,$$
其自然定义域为 $y>0$（记 `domain10`）。
起点 $(1,1,1)$、终点 $(1,3,\pi)$。

点的坐标以 `Fin 3 → ℝ` 表示（`p 0, p 1, p 2` 为 $x,y,z$）。
-/

/-- $\mathbb R^3$ 中的点（坐标按 `0,1,2` 取值）。 -/
abbrev Point3 := Fin 3 → ℝ

/-- 第 $i$ 个坐标方向的标准基向量。 -/
def basisVec10 (i : Fin 3) : Point3 :=
  Pi.single i 1

/-- 函数 `F` 沿第 `i` 个坐标方向的偏导数 $D F(p)(e_i)$。 -/
noncomputable def partialDeriv10 (F : Point3 → ℝ) (i : Fin 3) (p : Point3) : ℝ :=
  fderiv ℝ F p (basisVec10 i)

/-- 第 10 题向量场的 $x$ 分量 $P(x,y,z)=e^x\ln y$。 -/
noncomputable def P10 (p : Point3) : ℝ :=
  Real.exp (p 0) * Real.log (p 1)

/-- 第 10 题向量场的 $y$ 分量 $Q(x,y,z)=e^x/y+\sin z$。 -/
noncomputable def Q10 (p : Point3) : ℝ :=
  Real.exp (p 0) / p 1 + Real.sin (p 2)

/-- 第 10 题向量场的 $z$ 分量 $R(x,y,z)=y\cos z$。 -/
noncomputable def R10 (p : Point3) : ℝ :=
  p 1 * Real.cos (p 2)

/-- 第 10 题微分形式的定义域 $\{y>0\}$。 -/
def domain10 : Set Point3 :=
  {p | 0 < p 1}

/-- 函数 `F` 是 1-形式 $(P,Q,R)$ 在开集 `U` 上的势函数：
`F` 在 `U` 上可微，且其三个偏导数分别等于 $P,Q,R$。 -/
def IsPotentialOn10 (F P Q R : Point3 → ℝ) (U : Set Point3) : Prop :=
  DifferentiableOn ℝ F U ∧
    ∀ p ∈ U,
      partialDeriv10 F 0 p = P p ∧
      partialDeriv10 F 1 p = Q p ∧
      partialDeriv10 F 2 p = R p

/-- 微分形式 $(P,Q,R)$ 在 `U` 上是恰当的：存在势函数 $F$。 -/
def IsExactOn10 (P Q R : Point3 → ℝ) (U : Set Point3) : Prop :=
  ∃ F : Point3 → ℝ, IsPotentialOn10 F P Q R U

/-- 曲线积分起点 $A=(1,1,1)$。 -/
def start10 : Point3 := ![1, 1, 1]

/-- 曲线积分终点 $B=(1,3,\pi)$。 -/
noncomputable def end10 : Point3 := ![1, 3, Real.pi]

/-- 沿可微参数化曲线 $(\gamma,\gamma')$ 从 $a$ 到 $b$ 的第二型曲线积分
$$\int_a^b \bigl(P(\gamma(t))\gamma_0'(t)
  +Q(\gamma(t))\gamma_1'(t)+R(\gamma(t))\gamma_2'(t)\bigr)\,dt.$$ -/
noncomputable def lineIntegral10 (γ γ' : ℝ → Point3) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    P10 (γ t) * (γ' t) 0 +
      Q10 (γ t) * (γ' t) 1 +
      R10 (γ t) * (γ' t) 2

end

end awesome_exams.ma127.final.y2019_spring.p10
