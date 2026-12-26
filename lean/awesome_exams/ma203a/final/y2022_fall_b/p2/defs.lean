module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p2

@[expose] public section

/-!
# MA203a 2022 秋 期末 B 卷 第二大题的给定对象

题面：求出一个函数 $\varphi : \mathbb{R}^3 \to \mathbb{R}$，使得
$\operatorname{grad} \varphi = (x^2+\sin y,\ x\cos y+\sin z,\ y\cos z+z^2)$。

建模说明：
- 点与向量均用 `Fin 3 → ℝ` 表示，坐标依次为 $x=p\ 0$、$y=p\ 1$、$z=p\ 2$。
- 偏导数用单变量 `deriv` 复合 `Function.update` 定义。
- 给出显式势函数 `potential`，命题断言其梯度逐点等于目标向量场 `vecG`。
-/

/-- 向量场类型：$\mathbb{R}^3 \to \mathbb{R}^3$。 -/
abbrev VecField := (Fin 3 → ℝ) → (Fin 3 → ℝ)

/-- 函数 $f : \mathbb{R}^3 \to \mathbb{R}$ 在点 $p$ 沿第 $j$ 个坐标的偏导数。 -/
noncomputable def partialDeriv (j : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f (Function.update p j t)) (p j)

/-- 函数 $f : \mathbb{R}^3 \to \mathbb{R}$ 的梯度 $\operatorname{grad} f$。 -/
noncomputable def gradF (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => partialDeriv j f p

/-- 题面给定的向量场 $G(x,y,z) = (x^2+\sin y,\ x\cos y+\sin z,\ y\cos z+z^2)$。 -/
noncomputable def vecG : VecField := fun p =>
  ![(p 0) ^ 2 + Real.sin (p 1),
    p 0 * Real.cos (p 1) + Real.sin (p 2),
    p 1 * Real.cos (p 2) + (p 2) ^ 2]

/-- 所求的一个显式势函数
$\varphi(x,y,z) = \dfrac{x^3}{3} + x\sin y + y\sin z + \dfrac{z^3}{3}$。 -/
noncomputable def potential : (Fin 3 → ℝ) → ℝ := fun p =>
  (p 0) ^ 3 / 3 + p 0 * Real.sin (p 1) + p 1 * Real.sin (p 2) + (p 2) ^ 3 / 3

end

end awesome_exams.ma203a.final.y2022_fall_b.p2
