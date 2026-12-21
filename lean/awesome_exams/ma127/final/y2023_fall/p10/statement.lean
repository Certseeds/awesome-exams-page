module

public import awesome_exams.ma127.final.y2023_fall.p10.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p10

@[expose] public section

/-!
# MA127 2023 秋 期末 第十题

题面：计算向量场
$\mathbf F=yz^2\,\mathbf i+2xz^2\,\mathbf j+xyz\,\mathbf k$
沿球面 $x^2+y^2+z^2=1$ 与锥面 $z=\sqrt{x^2+y^2}$ 的交线，
按从上方看绕 $z$ 轴逆时针方向行进的环量。

独立核算：交线上 $x^2+y^2=z^2$ 且 $x^2+y^2+z^2=1$，
由 $z\ge0$ 得 $z=1/\sqrt2$、$x^2+y^2=1/2$，
即平面 $z=1/\sqrt2$ 上半径 $R=1/\sqrt2$ 的圆。
按 $\gamma(\theta)=(R\cos\theta,R\sin\theta,R)$（$0\le\theta\le2\pi$）：
$$\begin{aligned}
\oint_C \mathbf F\cdot d\mathbf r
&=\int_0^{2\pi}\left[
  (R\sin\theta)R^2(-R\sin\theta)
  +2(R\cos\theta)R^2(R\cos\theta)\right]d\theta\\
&=R^4\int_0^{2\pi}(-\sin^2\theta+2\cos^2\theta)\,d\theta
 =\frac14(-\pi+2\pi)=\frac{\pi}{4}.
\end{aligned}$$
（Stokes 公式检验：$\nabla\times\mathbf F=(-3xz,\ yz,\ z^2)$；
取圆盘 $z=1/\sqrt2,\ x^2+y^2\le1/2$，法向量 $+\mathbf k$ 与逆时针定向一致，
通量为 $z^2\cdot\pi R^2=\frac12\cdot\frac{\pi}{2}=\frac{\pi}{4}$。）
-/

/-- 第十题：参数曲线在 $[0, 2\pi)$ 上双射精确覆盖两曲面交线，
从 $z$ 轴正上方看呈逆时针定向，且该环量为 $\frac{\pi}{4}$。 -/
abbrev p10_stmt : Prop :=
  Set.BijOn curve10 (Set.Ico (0 : ℝ) (2 * Real.pi)) intersectionCurve10 ∧
    (∀ θ : ℝ, 0 < curve10 θ 0 * deriv (fun t => curve10 t 1) θ -
      curve10 θ 1 * deriv (fun t => curve10 t 0) θ) ∧
    circulation10 = Real.pi / 4

end

end awesome_exams.ma127.final.y2023_fall.p10
