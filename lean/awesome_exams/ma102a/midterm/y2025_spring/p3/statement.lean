module

public import awesome_exams.ma102a.midterm.y2025_spring.p3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p3

@[expose] public section

/-!
# MA102a 2025 春 期中 第三大题：命题陈述

原题面：求曲线 $x=a \cos t, y=a \sin t, z=t^{2}$ 的曲率 ( $a$ 是常数)。

参考结果（主代理已用 SymPy 精确核算）：
- $\mathbf r'(t)=(-a\sin t,a\cos t,2t)$，$\mathbf r''(t)=(-a\cos t,-a\sin t,2)$；
- $\mathbf r'\times\mathbf r''=(2a(\cos t+t\sin t),\,2a(\sin t-t\cos t),\,a^2)$；
- $\|\mathbf r'\times\mathbf r''\|^2=4a^2(1+t^2)+a^4=a^2(a^2+4+4t^2)$，
  $\|\mathbf r'\|^2=a^2+4t^2$。
- 对任意 $a\neq 0$（$a<0$ 时 $\sqrt{a^2}=|a|$），曲率为
  $\kappa(t)=\dfrac{|a|\sqrt{a^2+4+4t^2}}{(\sqrt{a^2+4t^2})^3}$，
  分母用自然数立方 `^ 3` 避免 `rpow`，
  且 $\sqrt{a^2+4t^2}\ge |a|>0$ 保证分母非零。

证明提示：
- `p3_deriv_stmt` 可用 `HasDerivAt.prodMk`（或分量求导后合并）证明；
  `deriv (curve3 a)` 各分量分别求导得 `-a * Real.sin t`、`a * Real.cos t`、`2 * t`。
- `p3_curvature_stmt`：展开 `curvature3`、`norm3`、`cross3` 与 `tangent3`，
  用 `Real.sin_sq_add_cos_sq` 或 `ring_nf` 化简根号内多项式；
  分子根号提出 `|a|`（`Real.sqrt_mul` 配合 `a ^ 2 = |a| ^ 2`），
  分母非零由 `Real.sqrt_pos.mpr` 及 `sq_pos_of_ne_zero` 得到。
-/

/-- 导数公式：`curve3` 导数为 `tangent3`，`tangent3` 导数为 `secondTangent3`。 -/
abbrev p3_deriv_stmt : Prop :=
  ∀ a t : ℝ,
    deriv (curve3 a) t = tangent3 a t ∧
      deriv (tangent3 a) t = secondTangent3 a t

/-- 曲率闭式值命题：对任意 $a\neq 0$ 与 $t\in\mathbb R$ 成立。 -/
abbrev p3_curvature_stmt : Prop :=
  ∀ a t : ℝ, a ≠ 0 →
    curvature3 a t =
      (|a| * Real.sqrt (a ^ 2 + 4 + 4 * t ^ 2)) / (Real.sqrt (a ^ 2 + 4 * t ^ 2)) ^ 3

/-- 第三大题总命题：求导关系与曲率闭式公式。 -/
abbrev p3_stmt : Prop :=
  p3_deriv_stmt ∧ p3_curvature_stmt

end

end awesome_exams.ma102a.midterm.y2025_spring.p3
