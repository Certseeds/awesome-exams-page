module

public import awesome_exams.ma101a.final.y2023_fall.p2.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p2

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 2 题（本题满分 10 分）

原题面（经核对原卷为 $\sin(\ln|x|)$，无倒数）：设
$f(x)=\begin{cases}x^2\sin(\ln|x|) & (x\ne0)\\0 & (x=0)\end{cases}$，
求 $f'(x)$。

形式化说明：

- `f` 定义在 `defs.lean` 中，在 $x\ne0$（包括 $x=\pm1$）处均有定义。
- 在 $x=0$ 处，差商为 $x\sin(\ln|x|)$，有界量乘无穷小量，故 $f'(0)=0$；
  命题用 `HasDerivAt f 0 0` 陈述（而非仅 `deriv f 0 = 0`，避免 Mathlib 对不可导点也返回 0 的约定）。
- 在 $x\ne0$ 处，由乘积与链式法则（$(\ln|x|)'=1/x$），
  $$f'(x)=2x\sin(\ln|x|)+x\cos(\ln|x|).$$
- 命题写作 `HasDerivAt f 0 0` 与上述导数公式处 `HasDerivAt` 的合取。
-/

/-- 第 2 题命题：$f'(0)=0$，且对 $x\ne0$ 有
$f'(x)=2x\sin(\ln|x|)+x\cos(\ln|x|)$。 -/
abbrev p2_stmt : Prop :=
  HasDerivAt f 0 0 ∧
    ∀ x : ℝ, x ≠ 0 →
      HasDerivAt f (2 * x * Real.sin (Real.log |x|) +
        x * Real.cos (Real.log |x|)) x

end

end awesome_exams.ma101a.final.y2023_fall.p2
