module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_3

@[expose] public section

/-- 称实数 `x` 是实数列 `a : ℕ → ℝ` 的一个**极限点**（亦称聚点或子列极限），如果
`x` 的任意邻域都包含数列 `a` 的无穷多项（按下标计重数）。精确地，采用如下 `ε`-`N`
定义：

`∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ |a n - x| < ε`，

即对任意误差 `ε > 0` 与任意起始下标 `N`，数列在 `N` 之后总有某一项落在 `x` 的
`ε`-邻域内。

该定义与“存在严格递增子列 `φ : ℕ → ℕ`，使得 `a ∘ φ` 收敛到 `x`”等价，也与
“对 `x` 的任意邻域 `U`，指标集 `{n : ℕ | a n ∈ U}` 是无限集”等价。这里采用数列极限点
的标准（子列极限）含义：不要求 `x` 等于数列的某一项，也不要求 `x` 的每个邻域包含无穷多个
**相异**的值；按重数计，每个邻域都含无穷多个下标（例如常数列的公共值也是其极限点）。 -/
def IsLimitPoint (a : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ |a n - x| < ε

/-- 称实数列 `a : ℕ → ℝ` 的每个实数都是其极限点，即 `a` 的极限点集合包含全体实数：
对任意 `x : ℝ`，`x` 都是 `a` 的极限点（按 `IsLimitPoint` 的定义）。 -/
def EveryRealIsLimitPoint (a : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, IsLimitPoint a x

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_3
