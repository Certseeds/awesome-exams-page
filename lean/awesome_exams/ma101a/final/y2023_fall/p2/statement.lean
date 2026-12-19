module

public import awesome_exams.ma101a.final.y2023_fall.p2.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p2

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 2 题（本题满分 10 分）

原题面：设
$f(x)=\begin{cases}x^2\sin(\frac{1}{\ln|x|}) & (x\ne0)\\0 & (x=0)\end{cases}$，
求 $f'(x)$。

形式化约定：

- `f` 定义在 `defs.lean` 中；Lean 的实数除法约定使 `f` 在 $x=\pm1$ 处有定义
  （取值为 $0$），但原式在 $x=\pm1$ 无定义，因此命题在 $x\ne0$ 的情形显式加入
  前提 $|x|\ne1$。
- 在 $x=0$ 处，差商为 $x\sin(1/\ln|x|)$，有界量乘无穷小量，故 $f'(0)=0$；
  命题用 `HasDerivAt f 0 0` 陈述（而非仅 `deriv f 0 = 0`，避免 Mathlib 对不可导点也返回 0 的约定）。
- 在 $x\ne0,\ |x|\ne1$ 处，由乘积与链式法则，
  $$f'(x)=2x\sin\frac1{\ln|x|}
    -\frac{x}{(\ln|x|)^2}\cos\frac1{\ln|x|}.$$
  其中 $\left(\ln|x|\right)'=1/x$。
- 命题写作 `HasDerivAt f 0 0` 与上述导数公式处 `HasDerivAt` 的合取。
-/

/-- 第 2 题命题：$f'(0)=0$，且对 $x\ne0,\ |x|\ne1$ 有
$f'(x)=2x\sin(1/\ln|x|)-\frac{x}{(\ln|x|)^2}\cos(1/\ln|x|)$。 -/
abbrev p2_stmt : Prop :=
  HasDerivAt f 0 0 ∧
    ∀ x : ℝ, x ≠ 0 → |x| ≠ 1 →
      HasDerivAt f (2 * x * Real.sin (1 / Real.log |x|) -
        x / (Real.log |x|) ^ 2 * Real.cos (1 / Real.log |x|)) x

end

end awesome_exams.ma101a.final.y2023_fall.p2
