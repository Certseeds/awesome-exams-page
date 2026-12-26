module

public import awesome_exams.ma212.midterm.y2025_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_1

@[expose] public section

/-!
# MA212 2025 春 期中 选择题 1-1

原题面：将 7 个人分成 3 组来执行相同的任务，其中一组有 3 个人，另外两组各 2 人，
问有多少种分组方式。选项：(A) 35、(B) 210、(C) 105、(D) 70。

独立核算与答案：任务相同故组无先后，两个 2 人组不可区分。
3 人组选法 $\binom73=35$，余下 4 人分成两个 2 人组有
$\binom42/2=3$ 种，故总数为
$$\binom73\cdot\frac{\binom42}{2}=35\cdot3=105,$$
正确选项为 (C)。
-/

/-- 选择题 1-1：分组数 $\binom73\binom42/2$ 等于 $105$。 -/
abbrev p1_1_stmt : Prop :=
  groupWays11 = 105

end

end awesome_exams.ma212.midterm.y2025_spring.p1_1
