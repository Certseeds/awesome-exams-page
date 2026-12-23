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

外法向第二型曲面积分 $\iint_{\partial\Omega} P\,dy\,dz+Q\,dz\,dx+R\,dx\,dy$
通过有限片参数曲面 `BoundarySurface` 的叉积面积元 `cross3 (partialU r) (partialV r)`
直接定义，不再将 Gauss 散度定理的结果硬编码为通量定义；一般三维正则闭曲面上的
Gauss 散度定理以显式结构化前提 `GaussData` 给出（与 2023 春第 8 题的 `GreenData` 一致）。
-/

/-- $\mathbb{R}^3=\mathrm{Fin}\,3\to\mathbb{R}$。 -/
abbrev Point3 := Fin 3 → ℝ

/-- 第 $i$ 个坐标方向的标准基向量。 -/
def basisVec (i : Fin 3) : Point3 :=
  Pi.single i 1

/-- 三维向量点积。 -/
def dot3 (u v : Point3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- 三维向量叉积。 -/
def cross3 (u v : Point3) : Point3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- 函数 $F$ 沿第 $i$ 个坐标方向的偏导数。 -/
noncomputable def partialDeriv (F : Point3 → ℝ) (i : Fin 3) (x : Point3) : ℝ :=
  fderiv ℝ F x (basisVec i)

/-- 向量场 $(P,Q,R)$ 的散度 $\partial_xP+\partial_yQ+\partial_zR$。 -/
noncomputable def divergence (P Q R : Point3 → ℝ) (x : Point3) : ℝ :=
  partialDeriv P 0 x + partialDeriv Q 1 x + partialDeriv R 2 x

/-- 向量场 $(P,Q,R)$ 在点 $x$ 处的取值。 -/
def vectorField (P Q R : Point3 → ℝ) (x : Point3) : Point3
  | 0 => P x
  | 1 => Q x
  | 2 => R x

/-- 参数曲面 $r(u,v)$ 关于第一个参数 $u$ 的偏导向量。 -/
noncomputable def partialU (r : ℝ × ℝ → Point3) (q : ℝ × ℝ) : Point3 :=
  fderiv ℝ r q (1, 0)

/-- 参数曲面 $r(u,v)$ 关于第二个参数 $v$ 的偏导向量。 -/
noncomputable def partialV (r : ℝ × ℝ → Point3) (q : ℝ × ℝ) : Point3 :=
  fderiv ℝ r q (0, 1)

/-- 单片定向参数曲面上向量场 $(P,Q,R)$ 的第二型曲面积分（通量）：
$$\iint_D (P,Q,R)(r(u,v)) \cdot (r_u \times r_v)\,du\,dv.$$ -/
noncomputable def patchFlux (r : ℝ × ℝ → Point3) (D : Set (ℝ × ℝ))
    (P Q R : Point3 → ℝ) : ℝ :=
  ∫ q in D, dot3 (vectorField P Q R (r q)) (cross3 (partialU r q) (partialV r q))

/-- 由正则封闭曲面围成的区域 $\Omega$：非空开连通、闭包紧、体积有限且为正。 -/
structure Region where
  carrier : Set Point3
  isOpen : IsOpen carrier
  isConnected : IsConnected carrier
  closureCompact : IsCompact (closure carrier)
  volumePos : 0 < (volume : Measure Point3) carrier
  volumeFinite : (volume : Measure Point3) carrier < ⊤

/-- 由有限片定向参数曲面片组成的闭边界 $\partial\Omega$（外法向定向）。 -/
structure BoundarySurface where
  numPatches : ℕ
  domain : Fin numPatches → Set (ℝ × ℝ)
  param : Fin numPatches → ℝ × ℝ → Point3

/-- 向量场 $(P,Q,R)$ 穿过闭边界 $\partial\Omega$ 外侧的第二型曲面积分（总通量）：
$$\iint_{\partial\Omega} P\,dy\,dz + Q\,dz\,dx + R\,dx\,dy.$$ -/
noncomputable def surfaceFlux (S : BoundarySurface) (P Q R : Point3 → ℝ) : ℝ :=
  ∑ k : Fin S.numPatches, patchFlux (S.param k) (S.domain k) P Q R

/-- 区域 $\Omega$ 及其外法向闭边界 $S=\partial\Omega$ 对 $C^1$ 向量场 $(P,Q,R)$ 满足的
Gauss 散度定理（由于 Mathlib 尚无一般三维正则闭曲面的散度定理，此处显式列出）：
$$\iint_{\partial\Omega} P\,dy\,dz + Q\,dz\,dx + R\,dx\,dy
  = \iiint_\Omega \operatorname{div}(P,Q,R)\,dx\,dy\,dz.$$ -/
structure GaussData (Ω : Region) (S : BoundarySurface) (P Q R : Point3 → ℝ) : Prop where
  gauss : surfaceFlux S P Q R = ∫ x in Ω.carrier, divergence P Q R x

/-- 函数 $f$ 在 $\Omega$ 上的积分平均值
$M(f)=\dfrac{1}{V(\Omega)}\iiint_\Omega f\,dx\,dy\,dz$。 -/
noncomputable def meanValue (Ω : Region) (f : Point3 → ℝ) : ℝ :=
  ((volume : Measure Point3).real Ω.carrier)⁻¹ * ∫ x in Ω.carrier, f x

end

end awesome_exams.ma102a.final.y2024_spring.p6
