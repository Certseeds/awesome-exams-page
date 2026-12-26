module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p2_1

@[expose] public section

/-!
# MA102a 2023 春 期中 第 2-1 题：定义

原题面：设 $f(x, y, z) = \ln(1+x^2) + e^y + \sin z$，
$g(\theta, \varphi) = (\sin\theta\cos\varphi, \sin\theta\sin\varphi, \cos\theta)$，
求 $h(\theta, \varphi) = f \circ g$ 的 Jacobi 矩阵。

这里将 $f \circ g$ 展开为等价的二元函数 `h`。
由于 $1 + \sin^2\theta\cos^2\varphi \ge 1 > 0$，对数项在 $\mathbb R^2$ 上处处有定义。
-/

/-- $h(\theta, \varphi) = (f \circ g)(\theta, \varphi)$，即
$\ln(1+\sin^2\theta\cos^2\varphi) + e^{\sin\theta\sin\varphi} + \sin(\cos\theta)$。 -/
noncomputable def h (p : ℝ × ℝ) : ℝ :=
  Real.log (1 + Real.sin p.1 ^ 2 * Real.cos p.2 ^ 2)
    + Real.exp (Real.sin p.1 * Real.sin p.2) + Real.sin (Real.cos p.1)

end

end awesome_exams.ma102a.midterm.y2023_spring.p2_1
