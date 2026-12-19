module

public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p7

@[expose] public section

/-!
# MA102a 2024 春 期末 第 7 题的给定对象

以欧氏空间 `EuclideanSpace ℝ (Fin n)` 表示 $\mathbb{R}^n$，其中
$n:\mathbb{N}$。题设条件为：存在 $\alpha>0$，使得对一切 $x,y\in\mathbb{R}^n$，
$$\langle f(x)-f(y),x-y\rangle\ge \alpha\|x-y\|^2.$$
-/

/-- 题设的强单调下界条件：$\alpha>0$ 且对一切 $x,y$ 有
$\langle f(x)-f(y),x-y\rangle\ge\alpha\|x-y\|^2$。 -/
def StrongMonotone {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop :=
  0 < α ∧ ∀ x y : EuclideanSpace ℝ (Fin n),
    α * ‖x - y‖ ^ 2 ≤ inner ℝ (f x - f y) (x - y)

end

end awesome_exams.ma102a.final.y2024_spring.p7
