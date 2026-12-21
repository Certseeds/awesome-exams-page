module

public import awesome_exams.ma127.final.y2024_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p6

@[expose] public section

/-!
# MA127 2024 春 期末 第六题

题面：数列 $a_n$ 递减且 $\lim\limits_{n\to\infty}a_n=0$。
若 $S_n=\sum\limits_{k=1}^{n}a_k\ (n=1,2,\cdots)$ 无界，
求幂级数 $\sum\limits_{n=1}^{\infty}a_n(x-1)^n$ 的收敛区间。

独立核算：递减且趋于 $0$ 蕴含 $a_n\ge0$。

- 令 $t=x-1$。当 $|t|<1$ 时，$a_n\le a_1$，故
  $|a_nt^n|\le a_1|t|^n$，级数绝对收敛，即 $x\in(0,2)$ 收敛。
- 当 $t=1$（即 $x=2$）时，级数为 $\sum a_n$；由 $S_n$ 无界，
  按自然顺序部分和的级数发散。
- 当 $t=-1$（即 $x=0$）时，级数为 $\sum(-1)^na_n$；
  因 $(a_n)$ 非负单调递减趋于 $0$，由 Leibniz 判别法收敛。
- 当 $|t|>1$ 时，若级数收敛，则通项 $a_nt^n\to0$，于是
  $a_n$ 被某个几何数列控制，导致 $\sum a_n$ 收敛，与 $S_n$ 无界矛盾；
  故发散。

综上收敛区间为 $x-1\in[-1,1)$，即 $x\in[0,2)$。
-/

/-- 第六题：在题设条件下，幂级数的收敛区间为 $[0,2)$。 -/
abbrev p6_stmt : Prop :=
  ∀ a : ℕ → ℝ,
    IsDecreasing6 a →
    HasLimitZero6 a →
    PartialSumsUnbounded6 a →
      ∀ x : ℝ, convergesAt6 a x ↔ x ∈ Set.Ico (0 : ℝ) 2

end

end awesome_exams.ma127.final.y2024_spring.p6
