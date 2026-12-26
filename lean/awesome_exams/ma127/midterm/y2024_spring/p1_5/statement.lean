module

public import awesome_exams.ma127.midterm.y2024_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_5

@[expose] public section

/-!
# MA127 2024 春 期中 选择题 1-5

原题面：如果 $\sum_{n=1}^{\infty}u_n$ 收敛，下面四个级数
$$\sum_{n=1}^{\infty}(u_n+u_{n+1})^2,\quad
  \sum_{n=1}^{\infty}\frac{u_n^2}{n},\quad
  \sum_{n=1}^{\infty}u_{2n-1}u_{2n},\quad
  \sum_{n=1}^{\infty}(u_n+2u_{n+1})$$
中必收敛的有几个？
(A) 1；(B) 2；(C) 3；(D) 4。

答案：**(A) 1**。逐项判断：
- 第 4 个必收敛：
  $\sum_{n=1}^N(u_n+2u_{n+1})
    =3\sum_{n=1}^Nu_n+2u_{N+1}-2u_1$，由 $u_{N+1}\to0$ 即得；
- 第 1 个不必收敛：取配对 $u_{2k-1}=c_k,\ u_{2k}=-c_k$
  （如 $k$ 为偶数时 $c_k=1/\sqrt{k/2+1}$，否则 $c_k=0$），
  则 $\sum u_n$ 的部分和收敛到 $0$，而
  $\sum(u_n+u_{n+1})^2=\sum(c_k-c_{k+1})^2$ 发散；
- 第 2 个不必收敛：取 $u_n=(-1)^n/\sqrt{\ln(n+2)}$，
  $\sum u_n$ 由 Leibniz 判别法收敛，而
  $u_n^2/n\sim1/(n\ln n)$ 的级数发散；
- 第 3 个不必收敛：取配对 $u_{2k-1}=1/\sqrt k,\ u_{2k}=-1/\sqrt k$，
  则 $\sum u_n$ 收敛至 $0$，而 $u_{2n-1}u_{2n}=-1/n$，
  $\sum u_{2n-1}u_{2n}$ 发散。

故必收敛的级数恰有 1 个。

形式化约定：
- 以 `u : ℕ → ℝ` 表示原题数列，`u k` 对应 $u_{k+1}$；
- 四个通项见 `defs.lean` 的 `term15_1`..`term15_4`；
- “$\sum u_n$ 收敛”用 `condSum15 u` 表示按自然顺序部分和收敛
  （包含条件收敛与绝对收敛）；
- “必收敛”按“对任意满足前提的数列都收敛”编码。命题断言：
  前三个“对所有收敛数列都收敛”的命题均为假，
  第四个为真，即必收敛的级数个数恰好为 1（选项 (A)）。
-/

/-- 第 1-5 题（正确选项 A）：若 $\sum u_n$ 收敛，则四个级数中
恰有第 4 个 $\sum(u_n+2u_{n+1})$ 必收敛，其余三个均有反例。 -/
abbrev p1_5_stmt : Prop :=
  ¬ (∀ u : ℕ → ℝ, condSum15 u →
    Summable (fun n : ℕ => term15_1 u n) (SummationFilter.conditional ℕ)) ∧
  ¬ (∀ u : ℕ → ℝ, condSum15 u →
    Summable (fun n : ℕ => term15_2 u n) (SummationFilter.conditional ℕ)) ∧
  ¬ (∀ u : ℕ → ℝ, condSum15 u →
    Summable (fun n : ℕ => term15_3 u n) (SummationFilter.conditional ℕ)) ∧
  (∀ u : ℕ → ℝ, condSum15 u →
    Summable (fun n : ℕ => term15_4 u n) (SummationFilter.conditional ℕ))

end

end awesome_exams.ma127.midterm.y2024_spring.p1_5
