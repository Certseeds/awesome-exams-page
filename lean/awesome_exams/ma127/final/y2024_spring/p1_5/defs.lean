module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p1_5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2024 春 期末 选择题 1-5 的给定对象

题面考察四个关于数项级数的命题。这里把题面数列 $a_1,a_2,\dots$
记为 `a : ℕ → ℝ` 的 `a 0, a 1, ...`（即 `a n` 表示 $a_{n+1}$），
并统一使用 `SummationFilter.conditional ℕ` 表示按自然顺序部分和收敛
（实数列的无条件 `Summable` 等价于绝对收敛，不能刻画条件收敛）。

记 `Converges15 a` 为 $\sum_{n=1}^\infty a_n$ 收敛；
`CounterexampleA15`、`CounterexampleB15`、`CounterexampleD15` 分别断言
选项 (A)(B)(D) 的原命题存在反例，`StatementC15` 是选项 (C) 的普遍断言。
-/

/-- 数项级数按自然顺序部分和收敛。 -/
noncomputable def Converges15 (a : ℕ → ℝ) : Prop :=
  Summable a (SummationFilter.conditional ℕ)

/-- 选项 (A) 的反例：存在 $a_n>0$ 使
$\lim_{n\to\infty} n^2(e^{1/n}-1)a_n=2$，但 $\sum a_n$ 发散。 -/
def CounterexampleA15 : Prop :=
  ∃ a : ℕ → ℝ,
    (∀ n : ℕ, 0 < a n) ∧
      Tendsto (fun n : ℕ =>
          ((n : ℝ) + 1) ^ 2 *
            (Real.exp (1 / ((n : ℝ) + 1)) - 1) * a n)
        atTop (𝓝 (2 : ℝ)) ∧
      ¬ Converges15 a

/-- 选项 (B) 的反例：存在 $a_n>0$ 且 $\frac{a_{n+1}}{a_n}<1$ 对所有 $n$ 成立，
但 $\sum a_n$ 发散。 -/
def CounterexampleB15 : Prop :=
  ∃ a : ℕ → ℝ,
    (∀ n : ℕ, 0 < a n) ∧
      (∀ n : ℕ, a (n + 1) / a n < 1) ∧
      ¬ Converges15 a

/-- 选项 (C) 的普遍断言：若 $\lim a_nb_n=1$，则 $\sum a_n$ 与
$\sum b_n$ 至少有一个发散。 -/
def StatementC15 : Prop :=
  ∀ a b : ℕ → ℝ,
    Tendsto (fun n : ℕ => a n * b n) atTop (𝓝 (1 : ℝ)) →
      ¬ Converges15 a ∨ ¬ Converges15 b

/-- 选项 (D) 的反例：存在收敛级数 $\sum a_n$，但
$\sum a_na_{n+1}$ 发散。 -/
def CounterexampleD15 : Prop :=
  ∃ a : ℕ → ℝ,
    Converges15 a ∧
      ¬ Converges15 (fun n : ℕ => a n * a (n + 1))

end

end awesome_exams.ma127.final.y2024_spring.p1_5
