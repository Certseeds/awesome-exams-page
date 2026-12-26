module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p6

@[expose] public section

/-!
# MA127 2023 春 期中 第六题（级数与极限）的给定对象

设 $0<b<a<1$。
- 6-1 级数通项（原下标从 $n=1$ 起）：
$$u_n=\frac{C_n}{\sqrt{(1+a^n)(1+b^n)}},\qquad
  C_n=\begin{cases}a^n,& n\ \text{奇},\\ b^n,& n\ \text{偶}.\end{cases}$$
以 `n : ℕ` 表示 $m=n+1$：`term61 a b n` 使用 $m=n+1$。
- 6-2 表达式 $\left(\frac{a^n}{n^2}+\frac{b^n}{n}\right)^{1/n}$，
同样以 $m=n+1$ 移位：`term62 a b n`
$=\frac{a^{n+1}}{(n+1)^2}+\frac{b^{n+1}}{n+1}$。
-/

/-- 第 6-1 题级数通项 $C_m/\sqrt{(1+a^m)(1+b^m)}$，$m=n+1$，
$C_m=a^m$（$m$ 奇）或 $b^m$（$m$ 偶）。 -/
noncomputable def term61 (a b : ℝ) (n : ℕ) : ℝ :=
  (if (n + 1) % 2 = 1 then a ^ (n + 1) else b ^ (n + 1)) /
    Real.sqrt ((1 + a ^ (n + 1)) * (1 + b ^ (n + 1)))

/-- 第 6-2 题表达式
$\frac{a^{n+1}}{(n+1)^2}+\frac{b^{n+1}}{n+1}$（下标移位 $m=n+1$）。 -/
noncomputable def term62 (a b : ℝ) (n : ℕ) : ℝ :=
  a ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 +
    b ^ (n + 1) / ((n + 1 : ℕ) : ℝ)

end

end awesome_exams.ma127.midterm.y2023_spring.p6
