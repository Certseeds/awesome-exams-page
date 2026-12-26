module

public import awesome_exams.ma127.midterm.y2019_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p4

@[expose] public section

/-!
# MA127 2019 春 期中 第四题（幂级数收敛半径与收敛区间）

原题面：
- 4-1：求级数
  $\displaystyle\sum_{n=0}^{\infty}\frac{(-1)^{n+1}2^n x^n}
    {\sqrt{n^2+n+1}}$
  的收敛半径与收敛区间；
- 4-2：$x$ 取何值时级数绝对收敛，何值时条件收敛？

结论：
- 由比值判别法
  $\left|\frac{a_{n+1}}{a_n}\right|\to2|x|$，得收敛半径 $R=\frac12$；
- 在 $x=-\frac12$ 处级数为
  $\sum\frac{(-1)^{n+1}(-1)^n}{\sqrt{n^2+n+1}}
   =-\sum\frac1{\sqrt{n^2+n+1}}$ 发散；
- 在 $x=\frac12$ 处级数为
  $\sum\frac{(-1)^{n+1}}{\sqrt{n^2+n+1}}$，由 Leibniz 判别法收敛，
  但绝对值级数与 $\sum\frac1n$ 比较发散，故条件收敛；
- 因此收敛点集（收敛区间）为 $\left(-\frac12,\frac12\right]$，
  绝对收敛于 $\left(-\frac12,\frac12\right)$，
  条件收敛仅于 $x=\frac12$，$x=-\frac12$ 及区间外发散。

形式化约定：
- `term4`、`series4`、`absSeries4` 见 `defs.lean`；
- 4-1 直接断言收敛点集为 $(-1/2,1/2]$（半径 $1/2$ 由区间长度体现）；
- 4-2 按参考答案的完整结论编码：$|x|<1/2$ 绝对收敛，
  $x=1/2$ 条件收敛，$x=-1/2$ 发散（结合 4-1 即得完整分类）。
-/

/-- 第 4-1 题：级数的收敛点集（收敛区间）为 $(-1/2,\,1/2]$。 -/
abbrev p4_1_stmt : Prop :=
  ∀ x : ℝ, series4 x ↔ (-(1 / 2 : ℝ) < x ∧ x ≤ (1 / 2 : ℝ))

/-- 第 4-2 题：$|x|<1/2$ 时绝对收敛，$x=1/2$ 条件收敛，$x=-1/2$ 发散。 -/
abbrev p4_2_stmt : Prop :=
  (∀ x : ℝ, |x| < (1 / 2 : ℝ) → absSeries4 x) ∧
    series4 (1 / 2) ∧
    ¬ absSeries4 (1 / 2) ∧
    ¬ series4 (-(1 / 2 : ℝ))

end

end awesome_exams.ma127.midterm.y2019_spring.p4
