module

public import awesome_exams.ma102a.final.y2024_spring.p7.defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p7

@[expose] public section

/-!
# MA102a 2024 春 期末 第 7 题

题面：设 $f:\mathbb{R}^n\to\mathbb{R}^n$ 是可微映射，满足
$$\langle f(x)-f(y),x-y\rangle\ge\alpha\|x-y\|^2,\qquad \forall x,y\in\mathbb{R}^n,$$
其中 $\alpha>0$ 为实数。证明：

- 7-1：$\det Jf(x)\ne0$，$\forall x\in\mathbb{R}^n$，其中 $Jf(x)$ 为 $f$ 在 $x$ 处的
  Jacobi 矩阵；
- 7-2：$f(\mathbb{R}^n)=\mathbb{R}^n$。

形式化约定：

- 在 `EuclideanSpace ℝ (Fin n)` 中工作，内积写作 `inner ℝ`；
- 7-1 中 Jacobi 行列式用 `(fderiv ℝ f x).det` 表示，只假设 `Differentiable ℝ f`；
- 7-2 中满射性写为 `Function.Surjective f`，同样只假设 `Differentiable ℝ f`。
-/

/-- 7-1：强单调可微映射的 Jacobi 行列式处处非零。 -/
abbrev p7_1_stmt : Prop :=
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ),
    StrongMonotone f α →
    Differentiable ℝ f →
    ∀ x : EuclideanSpace ℝ (Fin n), (fderiv ℝ f x).det ≠ 0

/-- 7-2：满足题设条件的可微映射 $f:\mathbb{R}^n\to\mathbb{R}^n$ 是满射。 -/
abbrev p7_2_stmt : Prop :=
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ),
    StrongMonotone f α →
    Differentiable ℝ f →
    Function.Surjective f

/-- 第 7 题两个小题的合取。 -/
abbrev p7_stmt : Prop :=
  p7_1_stmt ∧ p7_2_stmt

end

end awesome_exams.ma102a.final.y2024_spring.p7
