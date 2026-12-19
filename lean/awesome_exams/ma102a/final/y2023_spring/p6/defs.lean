module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p6

@[expose] public section

/-!
# MA102a 2023 春 期末 第 6 题的给定对象

题面：设 $\Sigma$ 为 $\mathbb{R}^3$ 中正则曲面，其参数方程为
$r=r(u,v),\ (u,v)\in D$，其中 $D$ 为 $(u,v)$ 平面上的有界闭区域。
又设 $f$ 为 $\Sigma$ 上的连续函数。证明：存在 $\Sigma$ 上一点 $p$，使得
$$\int_\Sigma f\,d\sigma=f(p)\,\sigma(\Sigma),$$
其中 $\sigma(\Sigma)$ 为 $\Sigma$ 的面积。

形式化中把参数域记为 $\mathbb{R}^2$ 中的集合 $D$，曲面用参数化
$r:D\to\mathbb{R}^3$ 与其面积元
$$J(u,v)=\left\|\partial_u r\times\partial_v r\right\|$$
描述；面积与第一型曲面积分分别为
$$\sigma(\Sigma)=\int_D J(u,v)\,du\,dv,\qquad
\int_\Sigma f\,d\sigma=\int_D f(r(u,v))J(u,v)\,du\,dv.$$
正则参数化要求 $r$ 连续可微、面积元连续且处处非零（这里把它作为
`IsRegularParam` 的显式条件）。
-/

/-- 平面参数点（坐标分量 `1` 为 $u$，`2` 为 $v$）。 -/
abbrev P2 := ℝ × ℝ

/-- $\mathbb{R}^3$ 中的点（坐标按 `0,1,2` 取值）。 -/
abbrev P3 := Fin 3 → ℝ

/-- $\mathbb{R}^3$ 中两向量的叉积。 -/
def cross33 (u v : P3) : P3 :=
  ![
    u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0
  ]

/-- $\mathbb{R}^3$ 中向量的欧氏范数。 -/
noncomputable def norm33 (u : P3) : ℝ :=
  Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)

/-- 参数曲面 $r$ 在一点处的面积元
$J(u,v)=\lVert\partial_u r(u,v)\times\partial_v r(u,v)\rVert$。 -/
noncomputable def surfaceElement (r : P2 → P3) (p : P2) : ℝ :=
  norm33
    (cross33
      (fderiv ℝ r p (1, 0))
      (fderiv ℝ r p (0, 1)))

/-- 参数曲面的正则性条件：连续可微、面积元连续且处处非零。 -/
structure IsRegularParam (r : P2 → P3) (D : Set P2) : Prop where
  continuous_r : ContinuousOn r D
  differentiable_r : DifferentiableOn ℝ r D
  continuous_elem : ContinuousOn (surfaceElement r) D
  regular : ∀ p ∈ D, surfaceElement r p ≠ 0

/-- 曲面面积 $\sigma(\Sigma)=\int_D J$。 -/
noncomputable def surfaceArea (r : P2 → P3) (D : Set P2) : ℝ :=
  ∫ p in D, surfaceElement r p

/-- 第一型曲面积分 $\int_\Sigma f\,d\sigma=\int_D f(r(p))J(p)$。 -/
noncomputable def surfaceIntegral (r : P2 → P3) (D : Set P2) (f : P3 → ℝ) : ℝ :=
  ∫ p in D, f (r p) * surfaceElement r p

end

end awesome_exams.ma102a.final.y2023_spring.p6
