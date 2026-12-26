module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_5

@[expose] public section

/-!
# MA127 2025 春 期中 选择题 1-5 的给定对象

题面两个级数（原下标从 $n=1$ 起）：
$$\sum_{n=1}^{\infty}(-1)^n\sqrt{n+2025}\sin\frac1{n^\alpha},\qquad
  \sum_{n=1}^{\infty}\frac{(-1)^n}{n^{2-\alpha}}.$$
这里用平移 $n\mapsto n+1$（$n\ge0$）表示原下标：
`term15a` 对应第一级数通项（符号为 $(-1)^{n+1}$，绝对值不变），
`term15b` 对应第二级数通项。

本题无答案文件，结论为主代理演算核定：
- 第一级数绝对收敛当且仅当 $\alpha>\frac32$
  （通项绝对值 $\sim n^{1/2-\alpha}$）；
- 第二级数条件收敛当且仅当 $0<2-\alpha\le1$，即 $1\le\alpha<2$；
- 两者合得 $\frac32<\alpha<2$，正确选项为 (D)。
-/

/-- 1-5 第一级数通项（下标平移后）
$a_n=(-1)^{n+1}\sqrt{n+1+2025}\sin\frac1{(n+1)^\alpha}$。 -/
noncomputable def term15a (α : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * Real.sqrt (((n + 1 : ℕ) : ℝ) + 2025) *
    Real.sin (1 / (((n + 1 : ℕ) : ℝ) ^ α))

/-- 1-5 第二级数通项（下标平移后）
$b_n=\frac{(-1)^{n+1}}{(n+1)^{2-\alpha}}$。 -/
noncomputable def term15b (α : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ (2 - α))

end

end awesome_exams.ma127.midterm.y2025_spring.p1_5
