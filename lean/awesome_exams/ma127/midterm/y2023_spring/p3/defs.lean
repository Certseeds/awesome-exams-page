module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p3

@[expose] public section

/-!
# MA127 2023 春 期中 第三题（幂级数的收敛域与绝对/条件收敛）的给定对象

题面幂级数
$$\sum_{n=1}^{\infty}\frac{\ln n}{n}(x-1)^n.$$
用下标平移 $m=n+1$（$n\ge0$）表示第 $m$ 项：
`term3 x n` $=\frac{\ln(n+1)}{n+1}(x-1)^{n+1}$。
（$n=0$ 即 $m=1$ 时 $\ln1=0$，首项为 $0$，与原级数从 $n=1$ 起一致。）
-/

/-- 第 3 题幂级数通项 $\dfrac{\ln(n+1)}{n+1}(x-1)^{n+1}$。 -/
noncomputable def term3 (x : ℝ) (n : ℕ) : ℝ :=
  (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)

end

end awesome_exams.ma127.midterm.y2023_spring.p3
