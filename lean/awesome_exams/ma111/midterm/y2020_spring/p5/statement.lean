module

public import awesome_exams.ma111.midterm.y2020_spring.p5.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p5

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 5 题

题面：设 $V$ 是有限维复向量空间，$A, G \in \operatorname{End}(V)$ 是两个可交换的线性变换，
设 $W$ 是 $A$ 的一个广义特征空间。

- 5-1：证明 $W$ 是 $G$ 的不变子空间。
- 5-2：$W$ 是否一定是 $G$ 的广义特征子空间？若是，请解释理由；若否，请给出反例。

本文件将 5-1 形式化为 `p5_1_stmt`（断言原全称命题为真），将 5-2 形式化为 `p5_2_stmt`
（断言“$W$ 一定是 $G$ 的广义特征子空间”这一全称判断为假，即存在反例）。
-/

/-- 第 5 题 (5-1)：若 `A, G` 是有限维复向量空间 `V` 上可交换的线性变换，且 `W` 是 `A` 的
一个广义特征子空间（`IsGeneralizedEigenspace A W`），则 `W` 在 `G` 下不变
（`IsInvariant G W`）。该命题为真。 -/
abbrev p5_1_stmt : Prop :=
  ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A G : Module.End ℂ V), Commute A G → ∀ (W : Submodule ℂ V),
      IsGeneralizedEigenspace A W → IsInvariant G W

/-- 第 5 题 (5-2)：命题“对任意有限维复向量空间 `V`、任意可交换的线性变换 `A, G ∈ End(V)`
以及 `A` 的任意广义特征子空间 `W`，`W` 都是 `G` 的广义特征子空间”为假，即存在反例。
该命题为真（答案是“否”）。 -/
abbrev p5_2_stmt : Prop :=
  ¬ (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (A G : Module.End ℂ V), Commute A G → ∀ (W : Submodule ℂ V),
        IsGeneralizedEigenspace A W → IsGeneralizedEigenspace G W)

end

end awesome_exams.ma111.midterm.y2020_spring.p5
