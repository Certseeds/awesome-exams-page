module

public import Mathlib.Probability.ConditionalProbability -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_2

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-2 的给定对象

原题面：为从 2 个次品、8 个正品的 10 个产品中将 2 个次品挑出，随机地从中
逐个测试，则不超过 4 次测试就把两个挑出的概率为 ______。

独立核算：把 10 个产品随机排列逐个测试，两个次品所在位置是 $\{0,\dots,9\}$
中的两个不同位置，有序位置对共 $10\cdot 9=90$ 个等可能。不超过 4 次测试
就挑出两个次品，等价于两个次品都出现在前 4 个位置 $\{0,1,2,3\}$ 中，
有序对数为 $4\cdot 3=12$。因此概率为
$$\frac{12}{90}=\frac{2}{15}.$$
-/

/-- 10 个位置中两个不同次品的有序位置对（样本空间）。 -/
def orderedPairs10 : Finset (Fin 10 × Fin 10) :=
  Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 ≠ p.2)

/-- 不超过 4 次测试即找出两个次品的事件：两个次品位置都在前 4 个位置
（`0,1,2,3`）中。 -/
def earlyPairs10 : Finset (Fin 10 × Fin 10) :=
  orderedPairs10.filter (fun p : Fin 10 × Fin 10 => p.1.val < 4 ∧ p.2.val < 4)

end

end awesome_exams.ma212.final.y2021_fall.p2_2
