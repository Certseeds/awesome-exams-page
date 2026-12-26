module

public import awesome_exams.ma102a.midterm.y2023_spring.p2_1.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p2_1

@[expose] public section

/-!
# MA102a 2023 春 期中 第 2-1 题

题面：设 $f(x, y, z) = \ln(1+x^2) + e^y + \sin z$，
$g(\theta, \varphi) = (\sin\theta\cos\varphi, \sin\theta\sin\varphi, \cos\theta)$，
求 $h(\theta, \varphi) = f \circ g$ 的 Jacobi 矩阵。

参考结果：Jacobi 矩阵为 $1 \times 2$ 矩阵
$$J_h(\theta, \varphi) = \begin{pmatrix} h_\theta & h_\varphi \end{pmatrix},$$
其中
$$h_\theta = \frac{\sin 2\theta \cos^2\varphi}{1+\sin^2\theta\cos^2\varphi}
  + \cos\theta\sin\varphi\,e^{\sin\theta\sin\varphi} - \sin\theta\cos(\cos\theta),$$
$$h_\varphi = -\frac{\sin^2\theta\sin 2\varphi}{1+\sin^2\theta\cos^2\varphi}
  + \sin\theta\cos\varphi\,e^{\sin\theta\sin\varphi}.$$

形式化约定：用两个方向导数（偏导数）的 `HasDerivAt` 断言合取表示 $1 \times 2$ Jacobi 矩阵，
两个分量分别对应矩阵的第一列 $h_\theta$ 与第二列 $h_\varphi$。
-/

/-- 第 2-1 题：对一切 $(\theta, \varphi) \in \mathbb R^2$，$h$ 关于 $\theta$ 与 $\varphi$ 的
偏导数（即 Jacobi 矩阵的两个分量）分别等于参考公式给出的表达式。 -/
abbrev p2_1_stmt : Prop :=
  ∀ θ φ : ℝ,
    HasDerivAt (fun u : ℝ => h (u, φ))
      ((Real.sin (2 * θ) * Real.cos φ ^ 2) / (1 + Real.sin θ ^ 2 * Real.cos φ ^ 2)
        + Real.cos θ * Real.sin φ * Real.exp (Real.sin θ * Real.sin φ)
        - Real.sin θ * Real.cos (Real.cos θ)) θ ∧
    HasDerivAt (fun v : ℝ => h (θ, v))
      (-(Real.sin θ ^ 2 * Real.sin (2 * φ)) / (1 + Real.sin θ ^ 2 * Real.cos φ ^ 2)
        + Real.sin θ * Real.cos φ * Real.exp (Real.sin θ * Real.sin φ)) φ

end

end awesome_exams.ma102a.midterm.y2023_spring.p2_1
