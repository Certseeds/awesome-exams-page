module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p2_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2024 春 期末 填空题 2-1 的给定对象

题面求极限
$$\lim_{n\to\infty}\sqrt[n]{2024\sin^2 n+\cos^2 n}.$$
这里 `seq21 n` 对应题面下标 $n+1$，用实数幂将 $n$ 次根写为
$(2024\sin^2 n+\cos^2 n)^{1/n}$；底数
$2024\sin^2 n+\cos^2 n=1+2023\sin^2 n\ge1$ 恒为正。
-/

/-- 数列第 $n+1$ 项（对应题面下标 $n=1,2,\dots$）：
$\sqrt[n]{2024\sin^2 n+\cos^2 n}$。 -/
noncomputable def seq21 (n : ℕ) : ℝ :=
  (2024 * (Real.sin ((n : ℝ) + 1)) ^ 2 +
      (Real.cos ((n : ℝ) + 1)) ^ 2) ^
    ((1 : ℝ) / ((n : ℝ) + 1))

end

end awesome_exams.ma127.final.y2024_spring.p2_1
