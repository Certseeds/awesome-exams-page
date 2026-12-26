module

public import awesome_exams.ma127.midterm.y2019_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p3

@[expose] public section

/-!
# MA127 2019 春 期中 第三题（数项级数敛散性）

原题面：判断下列级数绝对收敛、条件收敛还是发散，并说明理由：
- 3-1: $\sum_{n=1}^{\infty}(-1)^n\left(1-\frac1n\right)^{n^2}$；
- 3-2: $\sum_{n=1}^{\infty}(-1)^n e^{-1/n}$；
- 3-3: $\sum_{n=2019}^{\infty}(-1)^n\frac1{\sqrt{n^2-2019n+1}}$。

结论：
- 3-1 **绝对收敛**：根值判别法
  $\lim_n\bigl(1-\frac1n\bigr)^n=e^{-1}<1$，特别地 $n=1$ 项为 $0$；
- 3-2 **发散**：通项 $(-1)^n e^{-1/n}\to\pm1\ne0$；
- 3-3 **条件收敛**：$u_n=\frac1{\sqrt{n^2-2019n+1}}$ 正、单调递减趋于 $0$，
  由 Leibniz 判别法交错级数收敛；而 $u_n\sim\frac1n$，
  绝对值级数发散。

形式化约定：
- 通项与收敛谓词见 `defs.lean`；3-1、3-2 用 `n+1` 移位，
  3-3 用 `n+2019` 对应原下标；
- 绝对收敛写成绝对值的 `Summable`；条件收敛写成
  “按通常部分和语义 `Summable (SummationFilter.conditional ℕ)` 且
  绝对值级数不可和”。
-/

/-- 第 3-1 题：级数 $\sum(-1)^n(1-1/n)^{n^2}$ 绝对收敛。 -/
abbrev p3_1_stmt : Prop :=
  absSeries31

/-- 第 3-2 题：级数 $\sum(-1)^n e^{-1/n}$ 发散。 -/
abbrev p3_2_stmt : Prop :=
  ¬ series32

/-- 第 3-3 题：级数 $\sum(-1)^n/\sqrt{n^2-2019n+1}$ 条件收敛。 -/
abbrev p3_3_stmt : Prop :=
  series33 ∧ ¬ absSeries33

end

end awesome_exams.ma127.midterm.y2019_spring.p3
