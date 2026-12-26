module

public import awesome_exams.ma102a.vector_calculus

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p6

open MeasureTheory

@[expose] public section

/-!
# MA102a 2024 春 期末 第 6 题的给定对象

以 $\mathrm{Fin}\,3\to\mathbb{R}$ 表示 $\mathbb{R}^3$。题面中的向量场
$(P,Q,R)$ 为 $C^1(\mathbb{R}^3)$ 映射，其散度定义为
$$\operatorname{div}(P,Q,R)=\frac{\partial P}{\partial x}
  +\frac{\partial Q}{\partial y}+\frac{\partial R}{\partial z}.$$

形式化采用 `awesome_exams.ma102a.vector_calculus.SmoothBallDomain` 表示由
$C^2$ 保定向微分同胚映射欧氏单位球得到的三维光滑正则区域，其外法向第二型
曲面积分由球面参数边界直接定义。该模块已在纯 Mathlib v4.36.0 下无条件证明
Gauss 散度定理 `gauss_theorem_smoothBallDomain`，不再依赖外部 `GaussData` 假设。
-/

/-- $\mathbb{R}^3=\mathrm{Fin}\,3\to\mathbb{R}$。 -/
abbrev Point3 := vector_calculus.Point3

/-- 第 $i$ 个坐标方向的标准基向量。 -/
abbrev basisVec := vector_calculus.basisVec

/-- 三维向量点积。 -/
abbrev dot3 := vector_calculus.dot3

/-- 三维向量叉积。 -/
abbrev cross3 := vector_calculus.cross3

/-- 函数 $F$ 沿第 $i$ 个坐标方向的偏导数。 -/
noncomputable abbrev partialDeriv := vector_calculus.partialDeriv

/-- 向量场 $(P,Q,R)$ 的散度 $\partial_xP+\partial_yQ+\partial_zR$。 -/
noncomputable abbrev divergence := vector_calculus.divergence

/-- 向量场 $(P,Q,R)$ 在点 $x$ 处的取值。 -/
abbrev vectorField := vector_calculus.vectorField3

/-- 参数曲面 $r(u,v)$ 关于第一个参数 $u$ 的偏导向量。 -/
noncomputable abbrev partialU := vector_calculus.partialU

/-- 参数曲面 $r(u,v)$ 关于第二个参数 $v$ 的偏导向量。 -/
noncomputable abbrev partialV := vector_calculus.partialV

/-- 三维光滑正则球同胚区域。 -/
abbrev SmoothBallDomain := vector_calculus.SmoothBallDomain

/-- 向量场 $(P,Q,R)$ 穿过闭边界 $\partial\Omega$ 外侧的第二型曲面积分（总通量）：
$$\iint_{\partial\Omega} P\,dy\,dz + Q\,dz\,dx + R\,dx\,dy.$$ -/
noncomputable def surfaceFlux (dom : SmoothBallDomain) (P Q R : Point3 → ℝ) : ℝ :=
  dom.flux P Q R

/-- 函数 $f$ 在 $\Omega$ 上的积分平均值
$M(f)=\dfrac{1}{V(\Omega)}\iiint_\Omega f\,dx\,dy\,dz$。 -/
noncomputable def meanValue (dom : SmoothBallDomain) (f : Point3 → ℝ) : ℝ :=
  ((volume : Measure Point3).real dom.Ω)⁻¹ * ∫ x in dom.Ω, f x

end

end awesome_exams.ma102a.final.y2024_spring.p6
