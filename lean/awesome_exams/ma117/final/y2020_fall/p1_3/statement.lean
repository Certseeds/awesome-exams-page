module

public import awesome_exams.ma117.final.y2020_fall.p1_3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p1_3

@[expose] public section

/-!
# MA117 2020 秋 期末 第 1-3 题（选择题）

原题面：设
$$f(x)=\begin{cases}x^4\sin\frac1x,&x\ne0,\\0,&x=0.\end{cases}$$
则使 $f^{(n)}(0)$ 存在的最大正整数 $n$ 是（ ）。
选项：(A) 1，(B) 2，(C) 3，(D) 4。

正确选项：(B) 2。

命题 `p1_3_stmt` 精确陈述：
- $f$ 在 $0$ 处可导且 $f'(0)=0$；
- $f'$ 在 $0$ 处可导（即 $f''(0)$ 存在）且 $f''(0)=0$；
- $f''$ 在 $0$ 处不可导（即 $f'''(0)$ 不存在）。

由于 $f$ 在 $\mathbb{R}\setminus\{0\}$ 上光滑且 $f'$ 在 $0$ 处可导，`deriv (deriv f)`
确实等于二阶导数；$f'''(0)$ 不存在说明更大阶导数也不存在。因此最大 $n=2$。
-/

/-- 第 1-3 题：$f'(0)$、$f''(0)$ 存在且均为 $0$，但 $f'''(0)$ 不存在（最大 $n=2$）。 -/
abbrev p1_3_stmt : Prop :=
  DifferentiableAt ℝ f1_3 0 ∧
  deriv f1_3 0 = 0 ∧
  DifferentiableAt ℝ (deriv f1_3) 0 ∧
  deriv (deriv f1_3) 0 = 0 ∧
  ¬ DifferentiableAt ℝ (deriv (deriv f1_3)) 0

end

end awesome_exams.ma117.final.y2020_fall.p1_3
