module

public import Mathlib.Data.Nat.Choose.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_1

@[expose] public section

/-!
# MA212 2025 春 期中 选择题 1-1 的给定对象

原题面：将 7 个人分成 3 组来执行相同的任务，其中一组有 3 个人，另外两组各 2 人，
问有多少种分组方式。选项：(A) 35、(B) 210、(C) 105、(D) 70。

独立核算与答案：三组执行相同任务，组不区分先后（两个 2 人组互换视为同一种分组）。
先选 3 人组成 3 人组有 $\binom73=35$ 种；余下 4 人分成两个不分先后的 2 人组有
$\binom42/2=6/2=3$ 种。因此分组数为
$$35\cdot3=105,$$
正确选项为 (C)。

建模约定：`groupWays11` 直接按 $\binom73\cdot\binom42/2$ 计算；这里
$\binom42=6$ 被 $2$ 整除，故自然数除法精确。
-/

/-- 分组数 $\binom73\binom42/2$（两个 2 人组不区分先后）。 -/
def groupWays11 : ℕ :=
  (Nat.choose 7 3) * (Nat.choose 4 2) / 2

end

end awesome_exams.ma212.midterm.y2025_spring.p1_1
