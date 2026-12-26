module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p3

@[expose] public section

/-!
# MA127 2019 春 期中 第三题（数项级数敛散性）的给定对象

题面三个交错级数（原下标均从 $n=1$ 起）：
- 3-1: $\sum_{n=1}^{\infty}(-1)^n\left(1-\frac1n\right)^{n^2}$；
- 3-2: $\sum_{n=1}^{\infty}(-1)^n e^{-1/n}$；
- 3-3: $\sum_{n=2019}^{\infty}(-1)^n\frac1{\sqrt{n^2-2019n+1}}$。

其中 3-1、3-2 用下标平移 $n\mapsto n+1$（$n\ge0$）表示，
3-3 直接以 $n\ge0$ 表示原下标 $n+2019$。
按通常部分和极限语义的收敛用 `SummationFilter.conditional ℕ`，
绝对收敛用绝对值的普通 `Summable`。
-/

/-- 3-1 通项 $(-1)^n(1-1/n)^{n^2}$（原下标 $n\ge1$）。 -/
noncomputable def term31 (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (1 - 1 / (n : ℝ)) ^ (n ^ 2)

/-- 3-2 通项 $(-1)^n e^{-1/n}$（原下标 $n\ge1$）。 -/
noncomputable def term32 (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * Real.exp (-(1 : ℝ) / (n : ℝ))

/-- 3-3 通项 $(-1)^m/\sqrt{m^2-2019m+1}$，其中 $m=n+2019$。 -/
noncomputable def term33 (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 2019) /
    Real.sqrt (((n + 2019 : ℕ) : ℝ) ^ 2 -
      (2019 : ℝ) * ((n + 2019 : ℕ) : ℝ) + 1)

/-- 3-1 的绝对值级数 $\sum_{n\ge1}(1-1/n)^{n^2}$ 可和（绝对收敛）。 -/
noncomputable def absSeries31 : Prop :=
  Summable (fun n : ℕ => |term31 (n + 1)|)

/-- 3-2 的级数按通常部分和语义收敛。 -/
noncomputable def series32 : Prop :=
  Summable (fun n : ℕ => term32 (n + 1)) (SummationFilter.conditional ℕ)

/-- 3-3 的级数按通常部分和语义收敛。 -/
noncomputable def series33 : Prop :=
  Summable (fun n : ℕ => term33 n) (SummationFilter.conditional ℕ)

/-- 3-3 的绝对值级数 $\sum_{n\ge0}|term33 n|$ 可和。 -/
noncomputable def absSeries33 : Prop :=
  Summable (fun n : ℕ => |term33 n|)

end

end awesome_exams.ma127.midterm.y2019_spring.p3
