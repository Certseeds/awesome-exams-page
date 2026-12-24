module

public import Mathlib.Probability.ConditionalProbability -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_1

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-1 的给定对象

原题面：将 3 个一样的球随机地放入 4 个杯子中去，求杯中球的最大个数分别为
$1,2,3$ 的概率。

独立核算：因球相同，把每个杯子中球的个数记作 $(n_1,n_2,n_3,n_4)$，
其中 $n_i\in\mathbb N$ 且 $\sum n_i=3$，共有
$\binom{3+4-1}{3}=\binom63=20$ 种等可能的占用分布。
- 最大个数为 $1$：三个球分占三个杯子，即 $(1,1,1,0)$ 的排列数
  $\binom43=4$，概率 $\frac4{20}=\frac15$；
- 最大个数为 $2$：占用型为 $(2,1,0,0)$，选装 2 个球的杯子 $4$ 种、
  装 1 个球的杯子 $3$ 种，共 $4\cdot 3=12$ 种，概率
  $\frac{12}{20}=\frac35$；
- 最大个数为 $3$：三个球都在同一杯子，共 $4$ 种，概率
  $\frac4{20}=\frac15$。

答案分别为 $\frac15,\frac35,\frac15$。
（注：若把“随机放入”解释为 3 个可区分的球各自独立等概率落入 4 个杯子，
则样本点有 $4^3=64$ 个，答案会变为 $\frac38,\frac9{16},\frac1{16}$。
本题题面明确说“一样的球”，按占用分布等可能的经典解释取
$\frac15,\frac35,\frac15$。）
-/

/-- 4 个杯子中球数的所有可能占用向量（每杯至多 3 个球，总和为 3），
即满足 $\sum_{i=0}^3 n_i=3$ 的 $n:\operatorname{Fin}4\to\operatorname{Fin}4$。 -/
abbrev Occupancy31 :=
  {n : Fin 4 → Fin 4 // ∑ i : Fin 4, (n i : ℕ) = 3}

/-- 占用向量 $n$ 中单个杯子的最大球数。 -/
noncomputable def maxLoad31 (n : Occupancy31) : ℕ :=
  Finset.univ.sup (fun i : Fin 4 => (n.1 i : ℕ))

/-- 在 20 个等可能占用向量中，最大球数恰为 $k$ 的概率。 -/
noncomputable def prob31 (k : ℕ) : ℝ :=
  ((Finset.univ.filter (fun n : Occupancy31 => maxLoad31 n = k)).card : ℝ) /
    (Fintype.card Occupancy31 : ℝ)

end

end awesome_exams.ma212.final.y2021_fall.p3_1
