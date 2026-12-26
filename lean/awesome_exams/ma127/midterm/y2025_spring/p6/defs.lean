module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p6

@[expose] public section

/-!
# MA127 2025 春 期中 第六题的给定对象

题面：设数列 $\{a_n\}$ 满足
$a_{n+1}=2-\dfrac1{a_n}$，$a_1=2$。

这里用 `seq6 n` 表示 $a_{n+1}$（零下标平移）：`seq6 0 = 2`，
`seq6 (n+1) = 2 - 1 / seq6 n`。
本题无答案文件，结论为主代理演算核定：
闭式为 `seq6 n = (n + 2) / (n + 1)`，
数列递减且 $a_n\ge1$，极限为 $1$。
-/

/-- 第 6 题数列 $a_{n+1}=2-\dfrac1{a_n}$、$a_1=2$
（以 `seq6 n` 表示 $a_{n+1}$）。 -/
noncomputable def seq6 : ℕ → ℝ
  | 0 => 2
  | n + 1 => 2 - 1 / seq6 n

end

end awesome_exams.ma127.midterm.y2025_spring.p6
