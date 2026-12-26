module

public import awesome_exams.ma102a.midterm.y2025_spring.p5.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p5

@[expose] public section

/-!
# MA102a 2025 春 期中 第五大题：命题陈述

参考结果（已与答案文件 5-1、5-2 核对，主代理用 SymPy 精确核验）：
1. 第一基本量（公式对一切实数 $\theta, \varphi$ 成立，题面区间限制不影响恒等式）：
   - $\mathbf r_\theta = (a\cos\theta\cos\varphi,\ b\cos\theta\sin\varphi,\ -c\sin\theta)$；
   - $\mathbf r_\varphi = (-a\sin\theta\sin\varphi,\ b\sin\theta\cos\varphi,\ 0)$；
   - $E = a^2\cos^2\theta\cos^2\varphi + b^2\cos^2\theta\sin^2\varphi + c^2\sin^2\theta$；
   - $F = (b^2 - a^2)\sin\theta\cos\theta\sin\varphi\cos\varphi$；
   - $G = \sin^2\theta(a^2\sin^2\varphi + b^2\cos^2\varphi)$。
2. 在 $\theta = \varphi = \frac{\pi}{4}$ 处：
   - 切点 $P = (\frac{a}{2}, \frac{b}{2}, \frac{c\sqrt2}{2})$（即 $\frac{c}{\sqrt2}$）；
   - 法向量 $\mathbf n = \mathbf r_\theta \times \mathbf r_\varphi \parallel (bc, ac, \sqrt2 ab)$，
     也与隐式梯度 $(\frac{1}{a}, \frac{1}{b}, \frac{\sqrt2}{c})$ 平行；
   - 切平面标准方程 $\frac{x}{a} + \frac{y}{b} + \frac{\sqrt2 z}{c} = 2$。

证明提示：
- `p5_1_stmt` 中的两个 `deriv` 等式可对分量使用 `HasDerivAt` 后取 `.deriv`，
  或直接对三元组函数用 `HasDerivAt.prodMk`；点积展开后用
  `Real.sin_sq_add_cos_sq` 或先 `ring_nf` 再消去 `sin² + cos²`（如 `nlinarith` 或
  将 `Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2` 代入后 `ring`）。
- `p5_2_stmt` 的集合相等用 `ext p; simp only [gradTangentPlane, Set.mem_setOf_eq]`，
  由 `ha : a ≠ 0`、`hb : b ≠ 0`、`hc : c ≠ 0` 与 `Real.sq_sqrt`（$\sqrt2^2 = 2$）
  经 `field_simp` + `constructor <;> intro h <;> linarith`（或 `ring_nf`）互推。
-/

/-- 5-1 命题：偏导向量确为参数分量导数，且第一基本量 $E, F, G$ 等于参考公式。 -/
abbrev p5_1_stmt : Prop :=
  ∀ a b c θ φ : ℝ,
    deriv (fun t => rEll a b c t φ) θ = rTheta a b c θ φ ∧
      deriv (fun t => rEll a b c θ t) φ = rPhi a b c θ φ ∧
      dot3 (rTheta a b c θ φ) (rTheta a b c θ φ) =
        a ^ 2 * Real.cos θ ^ 2 * Real.cos φ ^ 2 +
          b ^ 2 * Real.cos θ ^ 2 * Real.sin φ ^ 2 + c ^ 2 * Real.sin θ ^ 2 ∧
      dot3 (rTheta a b c θ φ) (rPhi a b c θ φ) =
        (b ^ 2 - a ^ 2) * Real.sin θ * Real.cos θ * Real.sin φ * Real.cos φ ∧
      dot3 (rPhi a b c θ φ) (rPhi a b c θ φ) =
        Real.sin θ ^ 2 * (a ^ 2 * Real.sin φ ^ 2 + b ^ 2 * Real.cos φ ^ 2)

/-- 5-2 命题：参数切点 $P$ 在隐式椭球面上，且梯度切平面等于标准方程点集。 -/
abbrev p5_2_stmt : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    rEll a b c (Real.pi / 4) (Real.pi / 4) = (a / 2, b / 2, c * Real.sqrt 2 / 2) ∧
      (a / 2, b / 2, c * Real.sqrt 2 / 2) ∈ implicitEllipsoid a b c ∧
      gradTangentPlane a b c (a / 2, b / 2, c * Real.sqrt 2 / 2) =
        {p : ℝ × ℝ × ℝ | p.1 / a + p.2.1 / b + Real.sqrt 2 * p.2.2 / c = 2}

/-- 第五大题总命题：第一基本量与切平面方程的合取。 -/
abbrev p5_stmt : Prop :=
  p5_1_stmt ∧ p5_2_stmt

end

end awesome_exams.ma102a.midterm.y2025_spring.p5
