module

public import awesome_exams.ma127.midterm.y2024_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p7

@[expose] public section

/-!
# MA127 2024 春 期中 第七题

原题面：请分析下列 series 是 converge absolutely，converge conditionally，
还是 diverge？说明理由。
- 7-1：$\displaystyle\sum_{n=1}^{\infty}(-1)^n\sin\frac{1}{n^2}$；
- 7-2：$\displaystyle\sum_{n=1}^{\infty}\frac{(-1)^{n+1}}{2n+\sin^2n}$。

答案：
- 7-1：**绝对收敛**。由
  $$\left|\sin\frac{1}{n^2}\right|\le\frac{1}{n^2},$$
  与收敛的 $\sum1/n^2$ 比较即得；
- 7-2：**条件收敛**。$2n+\sin^2n$ 随 $n$ 严格递增且趋于 $+\infty$，
  由 Leibniz 判别法 $\sum(-1)^{n+1}/(2n+\sin^2n)$ 收敛；
  而 $\sum1/(2n+\sin^2n)\ge\sum1/(2n+1)$ 发散，故不绝对收敛。

形式化约定：
- `term71`,`absSeries71`,`term72`,`series72`,`absSeries72` 见 `defs.lean`；
- 7-1 命题直接断言绝对收敛（绝对值级数可和）；
- 7-2 命题断言按通常部分和意义收敛且绝对值级数不可和（即条件收敛）；
- 下标从 $n=1$ 起已用 `n+1` 移位；7-2 的符号幂次 $(-1)^{n+1}$ 在移位后
  为 $(-1)^{n+2}$。
-/

/-- 第 7-1 题：级数 $\sum_{n\ge1}(-1)^n\sin(1/n^2)$ 绝对收敛。 -/
abbrev p7_1_stmt : Prop :=
  absSeries71

/-- 第 7-2 题：级数 $\sum_{n\ge1}\frac{(-1)^{n+1}}{2n+\sin^2n}$ 条件收敛。 -/
abbrev p7_2_stmt : Prop :=
  series72 ∧ ¬ absSeries72

end

end awesome_exams.ma127.midterm.y2024_spring.p7
