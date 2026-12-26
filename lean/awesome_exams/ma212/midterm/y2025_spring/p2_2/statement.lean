module

public import awesome_exams.ma212.midterm.y2025_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_2

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-2

原题面：袋中装有 5 红球和 3 白球，每次取 1 球不放回，直到取出所有白球
为止。设停止时总取球次数为 $X$，求 $P(X=6)$。

独立核算与答案：$X=6$ 当且仅当前 5 次恰有 2 白 3 红且第 6 次取到
最后一个白球。故
$$P(X=6)=\frac{\binom32\binom53}{\binom85}\cdot\frac13
=\frac{5}{28}.$$
有序序列模型给出同样的比值
$\frac{\binom32\binom53\cdot5!}{8\cdot7\cdot6\cdot5\cdot4\cdot3}
=\frac{3600}{20160}=\frac{5}{28}$。
-/

/-- 填空题 2-2：$P(X=6)=5/28$，组合公式与有序序列计数一致。 -/
abbrev p2_2_stmt : Prop :=
  probX622 = (5 : ℚ) / 28 ∧
    (favorableDraws22 : ℚ) / (totalDraws22 : ℚ) = (5 : ℚ) / 28

end

end awesome_exams.ma212.midterm.y2025_spring.p2_2
