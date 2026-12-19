module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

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
-/

/-- $\mathbb{R}^3=\mathrm{Fin}\,3\to\mathbb{R}$。 -/
abbrev Point3 := Fin 3 → ℝ

/-- 第 $i$ 个坐标方向的标准基向量。 -/
def basisVec (i : Fin 3) : Point3 :=
  Pi.single i 1

/-- 函数 $F$ 沿第 $i$ 个坐标方向的偏导数。 -/
noncomputable def partialDeriv (F : Point3 → ℝ) (i : Fin 3) (x : Point3) : ℝ :=
  fderiv ℝ F x (basisVec i)

/-- 向量场 $(P,Q,R)$ 的散度 $\partial_xP+\partial_yQ+\partial_zR$。 -/
noncomputable def divergence (P Q R : Point3 → ℝ) (x : Point3) : ℝ :=
  partialDeriv P 0 x + partialDeriv Q 1 x + partialDeriv R 2 x

/-- 由正则封闭曲面围成的区域 $\Omega$：非空开连通、闭包紧、体积有限且为正。 -/
structure Region where
  carrier : Set Point3
  isOpen : IsOpen carrier
  isConnected : IsConnected carrier
  closureCompact : IsCompact (closure carrier)
  volumePos : 0 < (volume : Measure Point3) carrier
  volumeFinite : (volume : Measure Point3) carrier < ⊤

/-- 题面给出的外法向曲面积分条件
$$\iint_{\partial\Omega}P\,dy\,dz+Q\,dz\,dx+R\,dx\,dy=0.$$
由于 Mathlib 的散度定理只覆盖长方体区域，这里采用 Gauss 公式的等价形式
（将曲面积分化为区域 $\Omega$ 上的散度体积积分）来刻画该条件。 -/
noncomputable def zeroFlux (Ω : Region) (P Q R : Point3 → ℝ) : Prop :=
  ∫ x in Ω.carrier, divergence P Q R x = 0

/-- 函数 $f$ 在 $\Omega$ 上的积分平均值
$M(f)=\dfrac{1}{V(\Omega)}\iiint_\Omega f\,dx\,dy\,dz$。 -/
noncomputable def meanValue (Ω : Region) (f : Point3 → ℝ) : ℝ :=
  ((volume : Measure Point3).real Ω.carrier)⁻¹ * ∫ x in Ω.carrier, f x

end

end awesome_exams.ma102a.final.y2024_spring.p6
