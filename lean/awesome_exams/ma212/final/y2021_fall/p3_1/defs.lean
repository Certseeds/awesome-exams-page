module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_1

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-1 的给定对象

原题面：将 3 个一样的球随机地放入 4 个杯子中去，求杯中球的最大个数分别为
$1,2,3$ 的概率。

独立核算：古典概型标准放球模型（麦克斯韦-玻尔兹曼模型）：每个球独立等概率
地落入 4 个杯子中的某一个，样本空间为所有映射 `Fin 3 → Fin 4`，共有
$4^3 = 64$ 个等可能基本事件。
- 最大个数为 $1$：3 个球分别落入 3 个不同杯子，共有 $4 \times 3 \times 2 = 24$ 种，
  概率为 $\frac{24}{64} = \frac{3}{8}$；
- 最大个数为 $2$：恰有 1 个杯子放 2 个球、另 1 个杯子放 1 个球，共有
  $4 \times 3 \times \binom{3}{2} = 36$ 种，概率为 $\frac{36}{64} = \frac{9}{16}$；
- 最大个数为 $3$：3 个球全部落入同一个杯子，共有 $4$ 种，
  概率为 $\frac{4}{64} = \frac{1}{16}$。

答案分别为 $\frac{3}{8},\ \frac{9}{16},\ \frac{1}{16}$。
-/

/-- 3 个球依次独立随机落入 4 个杯子的样本空间（共 $4^3 = 64$ 个等可能基本事件）。 -/
abbrev Placement31 := Fin 3 → Fin 4

/-- 放法 `f` 中第 `c` 个杯子里的球数。 -/
def cupLoad31 (f : Placement31) (c : Fin 4) : ℕ :=
  (Finset.univ.filter (fun b : Fin 3 => f b = c)).card

/-- 放法 `f` 中单个杯子的最大球数。 -/
def maxLoad31 (f : Placement31) : ℕ :=
  Finset.univ.sup (fun c : Fin 4 => cupLoad31 f c)

/-- 在 64 个等可能基本事件中，杯中球的最大个数恰为 `k` 的概率。 -/
noncomputable def prob31 (k : ℕ) : ℝ :=
  ((Finset.univ.filter (fun f : Placement31 => maxLoad31 f = k)).card : ℝ) /
    (Fintype.card Placement31 : ℝ)

end

end awesome_exams.ma212.final.y2021_fall.p3_1
