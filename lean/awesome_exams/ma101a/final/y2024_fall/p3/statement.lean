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

- 把“在 $[-1,1]$ 上连续且具有连续且非负的三阶导数”采用**更强的全局假设**
  `ContDiff ℝ 3 f`（$f$ 在 $\mathbb{R}$ 上三阶连续可微，从而各阶导数连续），
  再加上精确的非负性条件 `∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ iteratedDeriv 3 f x`。
  之所以加强为全局 `ContDiff`：题面只给出闭区间 $[-1,1]$ 上的三阶导数，
  在 Lean 中闭区间端点处需用单侧导数 `iteratedDerivWithin`，处理较繁琐；
  而全局三阶连续可微是题面条件的自然充分强化，足以推出题面结论。
  在 $[-1,1]$ 上三阶导数非负这一条件仍严格按题面在闭区间上陈述。
- `iteratedDeriv 3 f` 表示 $f'''$；`deriv f 0` 表示 $f'(0)$。
- 证明思路：令 $g(x)=f(x)-f(-x)$，则 $g'''(x)=f'''(x)+f'''(-x)\ge0$（$x\in[0,1]$），
  故 $g''$ 在 $[0,1]$ 单调递增；由 $g''(0)=0$ 得 $g''\ge0$，从而 $g'$ 单调递增，
  再由 $g'(0)=2f'(0)$ 得 $g(x)-g'(0)x$ 在 $[0,1]$ 单调递增，
  在 $x=1$ 处即得 $f(1)-f(-1)\ge 2f'(0)$。
-/

/-- 第 3 题：设 $f$ 在 $\mathbb{R}$ 上三阶连续可微，且 $f'''(x)\ge0$ 对
$x\in[-1,1]$ 成立，则 $f(1)\ge f(-1)+2f'(0)$。 -/
abbrev p3_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    ContDiff ℝ 3 f →
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ iteratedDeriv 3 f x) →
    f 1 ≥ f (-1) + 2 * deriv f 0

end

end awesome_exams.ma101a.final.y2024_fall.p3
