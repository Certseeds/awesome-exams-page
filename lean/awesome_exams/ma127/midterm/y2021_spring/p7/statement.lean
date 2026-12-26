module

public import awesome_exams.ma127.midterm.y2021_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p7

@[expose] public section

/-!
# MA127 2021 春 期中 第七题

原题面：对幂级数
$f(x)=\sum_{n=1}^{\infty}\frac{n+2}{n(n+1)}x^n$，
- 7-1：$x$ 取何值时该幂级数收敛？
- 7-2：求其在收敛区间内的和。

答案：
- 7-1：比值判别法给出收敛半径 $R=1$。端点 $x=1$ 处通项
  $\sim1/n$ 发散；$x=-1$ 处为交错级数，通项
  $\frac{n+2}{n(n+1)}>0$ 单调递减趋于 $0$，由 Leibniz 判别法
  条件收敛。故收敛区间为 $[-1,1)$；
- 7-2：$\frac{n+2}{n(n+1)}=\frac2n-\frac1{n+1}$，用
  $\sum_{n\ge1}x^n/n=-\ln(1-x)$ 得
  $f(x)=1+\ln(1-x)(1/x-2)$（$x\ne0$，$|x|<1$），$f(0)=0$。

形式化约定：
- `term7`、`f7sum` 见 `defs.lean`；`term7 x 0 = 0`，故从 $n=0$
  求和与题面从 $n=1$ 求和一致；
- 7-1 用 `SummationFilter.conditional ℕ` 表示按自然顺序部分和收敛
  （左端点 $x=-1$ 为条件收敛）；
- 7-2 在 $|x|<1$ 内绝对收敛，直接用 `HasSum` 断言级数和为 `f7sum x`。
-/

/-- 第 7-1 题：幂级数收敛当且仅当 $-1\le x<1$。 -/
abbrev p7_1_stmt : Prop :=
  ∀ x : ℝ,
    Summable (fun n : ℕ => term7 x n) (SummationFilter.conditional ℕ) ↔
      -1 ≤ x ∧ x < 1

/-- 第 7-2 题：在收敛区间 $|x|<1$ 内级数和为
$1+\ln(1-x)(1/x-2)$（$x\ne0$），且 $f(0)=0$。 -/
abbrev p7_2_stmt : Prop :=
  ∀ x : ℝ, |x| < 1 → HasSum (fun n : ℕ => term7 x n) (f7sum x)

end

end awesome_exams.ma127.midterm.y2021_spring.p7
