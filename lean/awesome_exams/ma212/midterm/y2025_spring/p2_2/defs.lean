module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Init

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_2

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-2 的给定对象

原题面：一个不透明的袋子中装有 5 个红球和 3 个白球，每次取 1 球不放回，
直到取出所有白球为止。设停止时总取球次数为 $X$，求 $P(X=6)$。

独立核算与答案：$X=6$ 等价于前 5 次恰取到 3 红 2 白、第 6 次取到剩下的
那个白球。按组合计数：
前 5 次中选出 2 白 3 红的方式数为 $\binom32\binom53$，所有前 5 个抽球
（无序）方式数为 $\binom85$；此时剩下 1 白 2 红，第 6 次抽到白球的概率为
$1/3$。于是
$$P(X=6)=\frac{\binom32\binom53}{\binom85}\cdot\frac13
=\frac{3\cdot10}{56}\cdot\frac13=\frac{5}{28}.$$
等价地，把 8 个球视为可区分并考虑前 6 次的有序抽取：有利序列数为
$\binom32\binom53\cdot5!=3600$，总序列数为
$8\cdot7\cdot6\cdot5\cdot4\cdot3=20160$，比值为 $3600/20160=5/28$。

建模约定：`probX622` 用上述组合公式计算 $P(X=6)$；同时用
`favorableDraws22`、`totalDraws22` 记录有序序列计数模型作交叉核对。
-/

/-- 组合公式 $\binom32\binom53/\binom85\cdot\frac13$ 计算的有理概率。 -/
def probX622 : ℚ :=
  ((Nat.choose 3 2 : ℚ) * (Nat.choose 5 3 : ℚ) / (Nat.choose 8 5 : ℚ)) *
    ((1 : ℚ) / 3)

/-- 有序抽取模型下有利序列数：前 5 次 3 红 2 白任意排列，第 6 次白。 -/
def favorableDraws22 : ℕ :=
  (Nat.choose 3 2) * (Nat.choose 5 3) * Nat.factorial 5

/-- 有序抽取模型下总序列数：从 8 个球中依次取 6 个不同球。 -/
def totalDraws22 : ℕ :=
  8 * 7 * 6 * 5 * 4 * 3

end

end awesome_exams.ma212.midterm.y2025_spring.p2_2
