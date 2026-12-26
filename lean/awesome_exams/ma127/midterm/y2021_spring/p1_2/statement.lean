module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_2

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2021 春 期中 选择题 1-2

原题面：设 $a_n>0$ 对一切 $n$ 成立，下列哪项必真？
(A) 若 $\lim_{n\to\infty} n a_n=0$，则 $\sum a_n$ 收敛；
(B) 若 $\lim_{n\to\infty} n a_n=l$ 且 $l\ne0$，则 $\sum a_n$ 收敛；
(C) 若 $\lim_{n\to\infty} n a_n=l$ 且 $l\ne0$，则 $\sum a_n$ 发散；
(D) 以上都不对。

答案：**(C)**。由 $n a_n\to l\ne0$ 得 $a_n\sim l/n$，
与调和级数 $\sum 1/n$ 比较可知 $\sum a_n$ 发散。
(A) 错（如 $a_n=1/(n\ln n)$，$n a_n=1/\ln n\to0$ 但级数发散）；
(B) 错。

形式化约定：
- 级数按 `Summable`（对正项实数列即通常收敛）表述；
- 由于 $a_n>0$，若 $n a_n\to l$ 则必有 $l\ge0$，条件 $l\ne0$
  即 $l>0$；
- 命题断言若 $n a_n\to l\ne0$ 则 $\sum a_n$ 不收敛，对应选项 (C)。
-/

/-- 第 1-2 题（正确选项 C）：若 $a_n>0$ 且 $n a_n\to l\ne0$，
则 $\sum a_n$ 发散。 -/
abbrev p1_2_stmt : Prop :=
  ∀ a : ℕ → ℝ,
    (∀ n : ℕ, 0 < a n) →
    ∀ l : ℝ,
      l ≠ 0 →
      Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 l) →
      ¬ Summable a

end

end awesome_exams.ma127.midterm.y2021_spring.p1_2
