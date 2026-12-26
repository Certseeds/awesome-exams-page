module

public import awesome_exams.ma102a.final.y2024_spring.p6.defs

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

- `dom : SmoothBallDomain` 表示由 $C^2$ 保定向微分同胚映射欧氏单位球得到的三维光滑正则区域；
- `surfaceFlux dom P Q R` 通过球面参数边界的偏导叉积直接定义外法向
  第二型曲面积分 $\iint_{\partial\Omega} P\,dy\,dz+Q\,dz\,dx+R\,dx\,dy$；
- 题面通量为零条件直接写作 `surfaceFlux dom P Q R = 0`；
- 所需 Gauss 散度定理由 `awesome_exams.ma102a.vector_calculus.gauss_theorem_smoothBallDomain`
  无条件给出，不再依赖外部 `GaussData` 假设；
- `meanValue dom f` 为 $M(f)=\dfrac{1}{V(\Omega)}\iiint_\Omega f$；
- 结论中的点属 `closure dom.Ω`。
-/

/-- 第 6 题：散度定理结合积分平均值定理。 -/
abbrev p6_stmt : Prop :=
  ∀ (dom : SmoothBallDomain) (P Q R f : Point3 → ℝ),
    ContDiff ℝ 1 P →
    ContDiff ℝ 1 Q →
    ContDiff ℝ 1 R →
    Continuous f →
    surfaceFlux dom P Q R = 0 →
    ∃ x0 ∈ closure dom.Ω,
      divergence P Q R x0 = f x0 - meanValue dom f

end

end awesome_exams.ma102a.final.y2024_spring.p6
