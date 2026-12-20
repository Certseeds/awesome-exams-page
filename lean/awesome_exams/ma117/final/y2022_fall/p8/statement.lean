module

public import awesome_exams.ma117.final.y2022_fall.p8.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p8

@[expose] public section

/-!
# MA117 2022 秋 期末 第 8 题（证明题）

原题面：设 $f(x)$ 在 $[0,1]$ 上连续、在 $(0,1)$ 内可导，且
$f(0)=f(1)=0$，$f(\frac12)=1$。证明：
- 8-1：存在 $c\in(\frac12,1)$，使得 $f(c)=c$；
- 8-2：对任意实数 $k$，存在 $\xi\in(0,c)$，使得
  $f'(\xi)-k|f(\xi)-\xi|=1$。

形式化说明：
- `p8_1_stmt`：对任意满足 `Preconditions8 f` 的 $f$，存在 $c\in(\frac12,1)$
  使 $f(c)=c$。
- `p8_2_stmt`：对任意满足题设的 $f$ 与任意满足 8-1 条件的 $c\in(\frac12,1)$
  （$f(c)=c$），对任意 $k\in\mathbb R$，存在 $\xi\in(0,c)$ 使
  $f'(\xi)-k|f(\xi)-\xi|=1$。
  全称量化 `∀ c, IsC8 f c → ...` 严格强于存在量化，保证无论 8-1 选取哪一个
  满足 $f(c)=c$ 的 $c\in(\frac12,1)$，8-2 的结论均成立。
- `p8_stmt` 为两小问合取。
-/

/-- 8-1：存在 $c\in(\frac12,1)$ 使 $f(c)=c$。 -/
abbrev p8_1_stmt : Prop :=
  ∀ f : ℝ → ℝ, Preconditions8 f → ∃ c : ℝ, IsC8 f c

/-- 8-2：对任意满足 8-1 条件的 $c\in(\frac12,1)$（$f(c)=c$）以及任意实数 $k$，
存在 $\xi\in(0,c)$ 满足 $f'(\xi)-k|f(\xi)-\xi|=1$。 -/
abbrev p8_2_stmt : Prop :=
  ∀ f : ℝ → ℝ, Preconditions8 f →
    ∀ c : ℝ, IsC8 f c →
      ∀ k : ℝ, ∃ ξ : ℝ, 0 < ξ ∧ ξ < c ∧
        deriv f ξ - k * |f ξ - ξ| = 1

/-- 第 8 题总命题：8-1 与 8-2 的合取。 -/
abbrev p8_stmt : Prop :=
  p8_1_stmt ∧ p8_2_stmt

end

end awesome_exams.ma117.final.y2022_fall.p8
