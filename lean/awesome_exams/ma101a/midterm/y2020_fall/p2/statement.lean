module

public import awesome_exams.ma101a.midterm.y2020_fall.p2.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p2

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 2 题（计算题：求导）

原题面：计算下列函数的导数。

- 2-1：$y = \log_x 2$（$x > 0$，$x \ne 1$）；
- 2-2：$y = x^2$（$x > 0$）；
- 2-3：$y = |\sin x|^3$。

形式化约定：
- `Real.log` 为实数的自然对数；$\log_x 2$ 按数学分析惯例理解为以 $x$ 为底 $2$ 的对数，
  即 $\log_x 2 = \frac{\ln 2}{\ln x}$（见 `defs.lean` 中 `f2_1`）。
- `deriv f x` 是 Mathlib 的全局导数，在 `f` 于 `x` 可导时与通常的 $f'(x)$ 一致。
- 2-1 在 $x > 0$、$x \ne 1$ 上陈述；此时 `Real.log x` 有意义且非零。
- 2-2 严格按题面字面 $y = x^2$ 并保留题面定义域 $x > 0$（$x > 0$ 对求导结论冗余、
  疑为回忆版笔误，见 `p2_2_stmt` 的说明），不擅自把函数改成 $x^x$ 等其他形式。
- 2-3 对一切实数 $x$ 使用 `HasDerivAt` 同时陈述可导性与导数值，包括 $\sin x = 0$ 的点。
-/

/-- 第 2-1 题：函数 $y = \log_x 2 = \frac{\ln 2}{\ln x}$ 的导数为
$$y' = -\frac{\ln 2}{x(\ln x)^2},$$
在 $x > 0$、$x \ne 1$ 上成立。

即对任意实数 $x$，若 $x > 0$ 且 $x \ne 1$，则 `deriv f2_1 x` 等于
`- Real.log 2 / (x * (Real.log x) ^ 2)`。 -/
abbrev p2_1_stmt : Prop :=
  ∀ x : ℝ, 0 < x → x ≠ 1 →
    deriv f2_1 x = - Real.log 2 / (x * (Real.log x) ^ 2)

/-- 第 2-2 题：函数 $y = x^2$ 的导数为 $y' = 2x$。

关于题面：题面写作 $y = x^2\ (x > 0)$。按字面 $x^2$ 求导得 $2x$，该公式对一切实数
$x$ 都成立，因此题面中的 $x > 0$ 条件对求导结论是冗余的；这一条件暗示题面可能是
回忆版笔误（或原题另有未显示的信息），但本形式化严格按题面字面 $y = x^2$ 处理，
不擅自更改函数。为忠实题面，本命题保留定义域条件 $x > 0$ 并在此前提下陈述
（尽管如上所述该条件对结论冗余）：对任意 $x : \mathbb{R}$，若 $0 < x$，则
`deriv f2_2 x = 2 * x`。 -/
abbrev p2_2_stmt : Prop :=
  ∀ x : ℝ, 0 < x → deriv f2_2 x = 2 * x

/-- 第 2-3 题：函数 $y = |\sin x|^3$ 在一切实数 $x$ 处可导且导数为
$$y' = 3\sin x\,|\sin x|\cos x,$$
对一切实数 $x$ 成立（包括 $\sin x = 0$ 的点，此时导数为 $0$）。

即对任意 $x : \mathbb{R}$，`HasDerivAt f2_3 (3 * Real.sin x * |Real.sin x| * Real.cos x) x`。 -/
abbrev p2_3_stmt : Prop :=
  ∀ x : ℝ, HasDerivAt f2_3 (3 * Real.sin x * |Real.sin x| * Real.cos x) x

/-- 第 2 题合取命题：2-1、2-2、2-3 三小问的导数结论同时成立。 -/
abbrev p2_stmt : Prop := p2_1_stmt ∧ p2_2_stmt ∧ p2_3_stmt

end

end awesome_exams.ma101a.midterm.y2020_fall.p2
