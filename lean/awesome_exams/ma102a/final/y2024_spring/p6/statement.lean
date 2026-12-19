module

public import awesome_exams.ma102a.final.y2024_spring.p6.defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p6

@[expose] public section

/-!
# MA102a 2024 春 期末 第 6 题

题面：设 $P,Q,R\in C^1(\mathbb{R}^3)$，$f\in C(\mathbb{R}^3)$，且 $\Omega$ 为
$\mathbb{R}^3$ 中由正则封闭曲面 $\partial\Omega$ 围成的区域，满足
$$\iint_{\partial\Omega}P\,dy\,dz+Q\,dz\,dx+R\,dx\,dy=0,$$
其中 $\partial\Omega$ 的定向为区域 $\Omega$ 的外侧。证明：存在
$(x_0,y_0,z_0)\in\overline{\Omega}$，使得
$$\left(\frac{\partial P}{\partial x}+\frac{\partial Q}{\partial y}
+\frac{\partial R}{\partial z}\right)(x_0,y_0,z_0)=f(x_0,y_0,z_0)-M(f),$$
其中 $M(f)$ 为 $f$ 在 $\Omega$ 上的积分平均值。

形式化约定：

- `Region` 抽象由正则封闭曲面围成的区域（开、连通、闭包紧、体积有限且为正）；
- 由于 Mathlib 中的散度定理只覆盖长方体，`zeroFlux` 用 Gauss 公式的等价形式
  “散度在 $\Omega$ 上的体积积分为零” 编码题面的外法向曲面积分为零条件；
- `meanValue Ω f` 为 $M(f)=\dfrac{1}{V(\Omega)}\iiint_\Omega f$；
- 结论中的点属 `closure Ω.carrier`。
-/

/-- 第 6 题：散度定理结合积分平均值定理。 -/
abbrev p6_stmt : Prop :=
  ∀ (Ω : Region) (P Q R f : Point3 → ℝ),
    ContDiff ℝ 1 P →
    ContDiff ℝ 1 Q →
    ContDiff ℝ 1 R →
    Continuous f →
    zeroFlux Ω P Q R →
    ∃ x0 ∈ closure Ω.carrier,
      divergence P Q R x0 = f x0 - meanValue Ω f

end

end awesome_exams.ma102a.final.y2024_spring.p6
