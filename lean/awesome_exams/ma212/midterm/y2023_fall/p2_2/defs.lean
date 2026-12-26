module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-2 的给定对象

原题面：将 3 双不同筷子（共 6 支）随机分给 3 个人，每人 2 支，
则至少有一人拿到同一双筷子的概率为 $\underline{\quad\quad\quad}$。

独立核算与答案：把 6 支筷子看作可区分，随机分配等价于在满足每人 2 支的
$\frac{6!}{2!2!2!}=90$ 种等可能分配中均匀选取。
至少一人拿到同一双的对立事件是"无人拿到同一双"。
无人拿到同一双时，每人所拿两支来自不同双；这等价于一个 $3\times3$ 的
$0$-$1$ 矩阵（行人列筷子双）行列和均为 $2$，即某个置换矩阵的补矩阵，
共有 $3!=6$ 个；对每一双的两支筷子分配给对应的两个人有 $2^3=8$ 种，
故对立事件有 $6\cdot8=48$ 种。于是所求概率为
$$1-\frac{48}{90}=\frac{42}{90}=\frac7{15}.$$
也可由容斥直接数得至少一人同双的分配数为 $42$。

建模说明：在函数空间 `Fin 6 → Fin 3` 上取均匀测度（6 支筷子独立等可能地
标号为 $0,1,2$ 的三个人），再条件于 `eachTwo22`（每人恰得 2 支）。
此条件分布恰好是 $90$ 种合法分配的均匀分布；条件概率
$P(\text{atLeastOnePair22}\mid\text{eachTwo22})=42/90=7/15$。
筷子 $2k,2k+1$ 为同一双，由 `j.val / 2` 判断同双。
-/

/-- 条件"每人恰得 2 支筷子"：`Fin 6 → Fin 3` 中每个原像有 2 个元素。 -/
def eachTwo22 : Set (Fin 6 → Fin 3) :=
  {f : Fin 6 → Fin 3 | ∀ p : Fin 3,
    ((Finset.univ : Finset (Fin 6)).filter (fun j : Fin 6 => f j = p)).card = 2}

/-- 事件"至少有一人拿到同一双筷子"。 -/
def atLeastOnePair22 : Set (Fin 6 → Fin 3) :=
  {f : Fin 6 → Fin 3 | ∃ p : Fin 3, ∃ j k : Fin 6,
    j ≠ k ∧ f j = p ∧ f k = p ∧ j.val / 2 = k.val / 2}

/-- 函数空间 `Fin 6 → Fin 3` 上的均匀测度（共 $3^6$ 个分配函数）。 -/
noncomputable def assignmentMeasure22 : Measure (Fin 6 → Fin 3) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 6 → Fin 3))

end

end awesome_exams.ma212.midterm.y2023_fall.p2_2
