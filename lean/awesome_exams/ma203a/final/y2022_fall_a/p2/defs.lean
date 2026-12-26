module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p2

@[expose] public section

/-!
# MA203a 2022 秋 期末 A 卷 第二大题的给定对象与向量微分算子

题面：在 $\mathbb{R}^3$ 中，令 $F=(x e^{-y}+e^{-x},\ y e^{-z}+e^{-y},\ z e^{-x}+e^{-z})$。
证明：$F$ 是旋度场，并求出 $F$ 的一个向量势。

建模说明：
- 向量用 `Fin 3 → ℝ` 表示，坐标依次为 $x=p\ 0$、$y=p\ 1$、$z=p\ 2$。
- “旋度场”（无源场/管形场）即散度 $\operatorname{div} F = 0$，且在 $\mathbb{R}^3$ 上存在向量势 $G$ 使
  $\operatorname{curl} G = F$。命题中同时断言这两点，并给出显式向量势 `vecPotential`。
- 偏导数用单变量 `deriv` 复合 `Function.update` 定义，避免欧氏内积空间矩阵代数。
-/

/-- 向量场类型：$\mathbb{R}^3 \to \mathbb{R}^3$。 -/
abbrev VecField := (Fin 3 → ℝ) → (Fin 3 → ℝ)

/-- 函数 $f : \mathbb{R}^3 \to \mathbb{R}$ 在点 $p$ 沿第 $j$ 个坐标的偏导数。 -/
noncomputable def partialDeriv (j : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f (Function.update p j t)) (p j)

/-- 向量场的散度 $\operatorname{div} V = \partial_x V_0 + \partial_y V_1 + \partial_z V_2$。 -/
noncomputable def divV (V : VecField) (p : Fin 3 → ℝ) : ℝ :=
  partialDeriv 0 (fun q => V q 0) p + partialDeriv 1 (fun q => V q 1) p +
    partialDeriv 2 (fun q => V q 2) p

/-- 向量场的旋度：
$\operatorname{curl} V = (\partial_y V_2 - \partial_z V_1,\ \partial_z V_0 - \partial_x V_2,\
  \partial_x V_1 - \partial_y V_0)$。 -/
noncomputable def curlV (V : VecField) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv 1 (fun q => V q 2) p - partialDeriv 2 (fun q => V q 1) p,
    partialDeriv 2 (fun q => V q 0) p - partialDeriv 0 (fun q => V q 2) p,
    partialDeriv 0 (fun q => V q 1) p - partialDeriv 1 (fun q => V q 0) p]

/-- 题面给定的向量场 $F(x,y,z) = (x e^{-y}+e^{-x},\ y e^{-z}+e^{-y},\ z e^{-x}+e^{-z})$。 -/
noncomputable def F : VecField := fun p =>
  ![p 0 * Real.exp (-p 1) + Real.exp (-p 0),
    p 1 * Real.exp (-p 2) + Real.exp (-p 1),
    p 2 * Real.exp (-p 0) + Real.exp (-p 2)]

/-- $F$ 的一个显式向量势 $G = (y - y e^{-z} + z e^{-y},\ x - x z e^{-y} - z e^{-x},\ 0)$。 -/
noncomputable def vecPotential : VecField := fun p =>
  ![p 1 - p 1 * Real.exp (-p 2) + p 2 * Real.exp (-p 1),
    p 0 - p 0 * p 2 * Real.exp (-p 1) - p 2 * Real.exp (-p 0),
    0]

end

end awesome_exams.ma203a.final.y2022_fall_a.p2
