module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p1_3

@[expose] public section

/-!
# MA117 2021 秋 期末 第 1-3 题（选择题）的给定对象

原题面：设函数 $f(x)$ 在 $x=x_0$ 处存在三阶导数，且
$f'(x_0)=f''(x_0)=0$，$f^{(3)}(x_0)>0$，则
(A) $f(x)$ 在 $x_0$ 处取得极小值；
(B) $f(x)$ 在 $x_0$ 处取得极大值；
(C) $f(x)$ 在 $x_0$ 处没有极值；
(D) (A)(B)(C) 都不正确。

答案：(C) 在 $x_0$ 处没有极值。

推理：由三阶导数 $f^{(3)}(x_0)>0$ 存在，二阶导函数 $f''$ 在 $x_0$ 处可导且
导数为正，故在 $x_0$ 的去心邻域内 $f''$ 变号：左侧 $f''(x)<0$，右侧 $f''(x)>0$。
又 $f''(x_0)=0$，因此 $f'$ 在 $x_0$ 左侧严格递减、右侧严格递增，且
$f'(x_0)=0$，于是 $x_0$ 两侧充分近处都有 $f'(x)>0$。
所以 $f$ 在 $x_0$ 两侧均严格递增，$x<x_0$ 时 $f(x)<f(x_0)$，
$x>x_0$ 时 $f(x)>f(x_0)$，既非局部极小也非局部极大。
（三阶导数在一点存在本身并不能保证 Taylor 展开中三阶项连续，但由导数定义
仍有 $f''(x)=(x-x_0)f^{(3)}(x_0)+o(x-x_0)$，符号仍由 $f^{(3)}(x_0)>0$ 决定。）
-/

/-- 函数 `f` 在 `x0` 处三阶可导且三阶导数为 `c`：在 `x0` 的某邻域内
`f` 与 `f'` 均可导（从而二阶导数存在），且 `f'' = deriv (deriv f)`
在 `x0` 处可导、导数为 `c`。 -/
def HasThirdDerivAt3 (f : ℝ → ℝ) (x0 c : ℝ) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (x0 - δ) (x0 + δ),
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x) ∧
    HasDerivAt (deriv (deriv f)) c x0

end

end awesome_exams.ma117.final.y2021_fall.p1_3
