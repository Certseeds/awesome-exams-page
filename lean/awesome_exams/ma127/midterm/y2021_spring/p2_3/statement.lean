module

public import awesome_exams.ma127.midterm.y2021_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_3

@[expose] public section

/-!
# MA127 2021 春 期中 填空题 2-3

原题面：若 $\sum_{n=2}^{\infty}\left(\tan\frac1n-k\ln\left(1-\frac1n\right)\right)$
收敛，则 $k=$ $\underline{\quad\quad\quad}$。

答案：$-1$。令 $x=1/n\to0$，Taylor 展开
$$\tan x=x+\frac{x^3}{3}+O(x^5),\qquad
  \ln(1-x)=-x-\frac{x^2}{2}-\frac{x^3}{3}+O(x^4),$$
故通项为 $(1+k)x+\frac{k}{2}x^2+O(x^3)$。
收敛要求主导项系数 $1+k=0$，即 $k=-1$；此时通项为
$-\frac{1}{2n^2}+O(n^{-4})$，级数绝对收敛。

形式化约定：
- `term23` 见 `defs.lean`，下标平移 $n+2$ 对应原题 $n\ge2$；
- 命题断言 `Summable` 的充要条件为 $k=-1$；
  此处级数在 $k=-1$ 时通项最终为负且绝对值级数收敛，
  在 $k\ne-1$ 时通项最终同号且与 $1/n$ 同阶，
  故无条件可和 `Summable` 与通常收敛性一致。
-/

/-- 第 2-3 题：级数收敛当且仅当 $k=-1$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ k : ℝ,
    Summable (fun n : ℕ => term23 k n) ↔ k = -1

end

end awesome_exams.ma127.midterm.y2021_spring.p2_3
