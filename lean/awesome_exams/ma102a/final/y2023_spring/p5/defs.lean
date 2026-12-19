module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p5

@[expose] public section

/-!
# MA102a 2023 春 期末 第 5 题的给定对象

题面：计算曲面积分
$$\iint_\Sigma(x^2+3z)\,dydz+(xy^2+yz^2)\,dzdx,$$
其中 $\Sigma$ 为球面 $x^2+y^2+z^2=1$ 位于 $z\ge0$ 部分的上侧
（法向量与 $z$ 轴正向夹角不超过 $\pi/2$）。

用上半球面的参数化（$0\le\theta\le2\pi,\ 0\le\varphi\le\pi/2$）
$$r(\theta,\varphi)=(\sin\varphi\cos\theta,\ \sin\varphi\sin\theta,\ \cos\varphi).$$
有向面积向量元不手工写入化简式，而是由参数偏导的叉积定义：
$$r_\varphi\times r_\theta=(\partial_\varphi r)\times(\partial_\theta r),$$
在参数区间内它等于 $\sin\varphi\,r(\theta,\varphi)$（向外、上侧）；
向量场 $\mathbf F=(P,Q,R)=(x^2+3z,\,xy^2+yz^2,\,0)$ 的曲面积分为
$$\int_0^{\pi/2}\int_0^{2\pi}
\mathbf F(r(\theta,\varphi))\cdot\bigl(r_\varphi\times r_\theta\bigr)\,d\theta\,d\varphi.$$
-/

/-- $\mathbb{R}^3$ 中的点（坐标按 `0,1,2` 取值）。 -/
abbrev P3 := Fin 3 → ℝ

/-- 上半单位球面的参数化
$r(\theta,\varphi)=(\sin\varphi\cos\theta,\sin\varphi\sin\theta,\cos\varphi)$。 -/
noncomputable def spherePoint5 (θ φ : ℝ) : P3 :=
  ![
    Real.sin φ * Real.cos θ,
    Real.sin φ * Real.sin θ,
    Real.cos φ
  ]

/-- 第 5 题中的向量场 $\mathbf F=(x^2+3z,\ xy^2+yz^2,\ 0)$。 -/
def vectorField5 (p : P3) : P3 :=
  ![
    (p 0) ^ 2 + 3 * p 2,
    p 0 * (p 1) ^ 2 + p 1 * (p 2) ^ 2,
    0
  ]

/-- $\mathbb{R}^3$ 中两向量的标准内积。 -/
def dot3 (u v : P3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- $\mathbb{R}^3$ 中两向量的叉积。 -/
def cross3 (u v : P3) : P3 :=
  ![
    u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0
  ]

/-- 参数化对 $\theta$ 的偏导 $\partial_\theta r$。 -/
noncomputable def partialTheta5 (θ φ : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => spherePoint5 s φ i) θ

/-- 参数化对 $\varphi$ 的偏导 $\partial_\varphi r$。 -/
noncomputable def partialPhi5 (θ φ : ℝ) : P3 :=
  fun i => deriv (fun s : ℝ => spherePoint5 θ s i) φ

/-- 有向面积向量元 $r_\varphi\times r_\theta$。 -/
noncomputable def orientedAreaElement5 (θ φ : ℝ) : P3 :=
  cross3 (partialPhi5 θ φ) (partialTheta5 θ φ)

/-- 第 5 题曲面积分的被积函数
$\mathbf F(r(\theta,\varphi))\cdot(r_\varphi\times r_\theta)$。 -/
noncomputable def fluxIntegrand5 (θ φ : ℝ) : ℝ :=
  dot3 (vectorField5 (spherePoint5 θ φ)) (orientedAreaElement5 θ φ)

/-- 第 5 题的曲面积分（通量积分），按上述参数化定义。 -/
noncomputable def flux5 : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2),
    ∫ θ in (0 : ℝ)..(2 * Real.pi), fluxIntegrand5 θ φ

end

end awesome_exams.ma102a.final.y2023_spring.p5
