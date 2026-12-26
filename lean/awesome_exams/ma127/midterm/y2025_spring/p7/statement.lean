module

public import awesome_exams.ma127.midterm.y2025_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p7

@[expose] public section

/-!
# MA127 2025 春 期中 第七题

原题面：
- 7-1：求级数
  $$\sum_{n=1}^{\infty}\frac{(-1)^{n+1}2^nx^n}{\sqrt{n^2-n+1}}$$
  的收敛半径和收敛域；
- 7-2：$x$ 取哪些值时级数绝对收敛，取哪些值时级数条件收敛？

答案（无答案文件，主代理演算核定）：
- 7-1：由比值判别法收敛半径 $R=\frac12$；$x=-\frac12$ 时
  级数为 $-\sum\frac1{\sqrt{n^2+n+1}}$ 发散；$x=\frac12$ 时
  为交错级数 $\sum\frac{(-1)^n}{\sqrt{n^2+n+1}}$，由 Leibniz 判别法
  收敛，故收敛域为 $(-\frac12,\frac12]$；
- 7-2：$|x|<\frac12$ 时绝对收敛；$x=\frac12$ 时条件收敛；
  $x=-\frac12$ 时发散。

形式化约定：
- `term7` 见 `defs.lean`（下标已用 $n+1$ 平移）；
- 7-1 用 `SummationFilter.conditional ℕ` 表示按通常部分和语义收敛，
  断言对一切实数 $x$ 收敛当且仅当 $-\frac12<x\le\frac12$；
- 7-2 分别断言 $|x|<\frac12$ 时绝对值级数可和、$x=\frac12$ 时
  级数按通常部分和语义收敛但不绝对收敛、$x=-\frac12$ 时不收敛。
-/

/-- 第 7-1 题：幂级数的收敛域为 $(-1/2,\,1/2]$。 -/
abbrev p7_1_stmt : Prop :=
  ∀ x : ℝ,
    Summable (fun n : ℕ => term7 x n) (SummationFilter.conditional ℕ) ↔
      -(1 / 2 : ℝ) < x ∧ x ≤ 1 / 2

/-- 第 7-2 题：$|x|<1/2$ 时绝对收敛，$x=1/2$ 时条件收敛，
$x=-1/2$ 时发散。 -/
abbrev p7_2_stmt : Prop :=
  (∀ x : ℝ, |x| < (1 / 2 : ℝ) → Summable (fun n : ℕ => |term7 x n|)) ∧
    Summable (fun n : ℕ => term7 (1 / 2) n) (SummationFilter.conditional ℕ) ∧
      ¬ Summable (fun n : ℕ => |term7 (1 / 2) n|) ∧
        ¬ Summable (fun n : ℕ => term7 (-(1 / 2)) n)
            (SummationFilter.conditional ℕ)

end

end awesome_exams.ma127.midterm.y2025_spring.p7
