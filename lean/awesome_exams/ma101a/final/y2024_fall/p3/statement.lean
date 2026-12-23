module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2024_fall.p3

@[expose] public section

/-!
# MA101a 2024 秋 期末 第 3 题（三阶导数非负的 Taylor 型估计）

原题面：设 $f(x)$ 在区间 $[-1,1]$ 上连续，且有连续且非负的三阶导数，证明：
$$f(1) \ge f(-1) + 2f'(0).$$

形式化约定与假设说明：

- 严格按题面闭区间 $[-1,1]$ 形式化：使用
  `ContDiffOn ℝ 3 f (Set.Icc (-1 : ℝ) 1)`（$f$ 在 $[-1,1]$ 上三阶连续可微，
  端点按单侧导数理解）与
  `∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ iteratedDerivWithin 3 f (Set.Icc (-1 : ℝ) 1) x`。
- `deriv f 0` 表示 $f'(0)$（因 $0 \in (-1, 1)$ 为内点，`deriv f 0` 与区间内导数一致）。
- 证明思路：令 $g(x)=f(x)-f(-x)$，在 $[-1,1]$ 上 $g$ 三阶连续可微，且对内点
  $x\in(0,1)$ 有 $g'''(x)=f'''(x)+f'''(-x)\ge0$，逐次应用单调性定理即可得
  $f(1)-f(-1)\ge 2f'(0)$。
-/

/-- 第 3 题：设 $f$ 在 $[-1,1]$ 上三阶连续可微，且 $f'''(x)\ge0$ 对
$x\in[-1,1]$ 成立，则 $f(1)\ge f(-1)+2f'(0)$。 -/
abbrev p3_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    ContDiffOn ℝ 3 f (Set.Icc (-1 : ℝ) 1) →
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ iteratedDerivWithin 3 f (Set.Icc (-1 : ℝ) 1) x) →
    f 1 ≥ f (-1) + 2 * deriv f 0

end

end awesome_exams.ma101a.final.y2024_fall.p3
