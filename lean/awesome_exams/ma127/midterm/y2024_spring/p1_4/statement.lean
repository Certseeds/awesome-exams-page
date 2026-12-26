module

public import awesome_exams.ma127.midterm.y2024_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_4

@[expose] public section

/-!
# MA127 2024 春 期中 选择题 1-4

原题面：有级数
$$\sum_{n=1}^{\infty}\left(\frac{\sin^{p}n}{n^{2}}+\frac{(-1)^{n}}{n}\right)
  \quad(p>0),$$
描述中一定正确的是
(A) It diverges；(B) It converges conditionally；
(C) It converges absolutely；(D) Its convergence depends on $p$。

答案：**(B) 条件收敛**。
- $\left|\dfrac{\sin^pn}{n^2}\right|\le\dfrac1{n^2}$，第一项绝对收敛；
- $\sum(-1)^n/n$ 条件收敛；
- 和级数的绝对值在 $n$ 为偶数时至少为
  $\frac1{n+1}-\frac1{(n+1)^2}$，这些项构成的子级数发散，
  故和级数不绝对收敛。

形式化约定：
- `term14`,`series14`,`absSeries14` 见 `defs.lean`；
- 为规避 $\sin^pn$ 在 $p$ 非整数时的非实问题，题面用 $|\sin n|^p$ 表示；
- 命题断言对任意 $p>0$，级数按通常部分和意义收敛，且绝对值级数发散
  （即条件收敛，对应选项 (B)）。
-/

/-- 第 1-4 题（正确选项 B）：对任意 $p>0$，级数
$\sum_{n\ge1}\left(\frac{|\sin n|^p}{n^2}+\frac{(-1)^n}{n}\right)$
条件收敛（收敛但不绝对收敛）。 -/
abbrev p1_4_stmt : Prop :=
  ∀ p : ℝ, 0 < p → series14 p ∧ ¬ absSeries14 p

end

end awesome_exams.ma127.midterm.y2024_spring.p1_4
