module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p5

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 5 题：定义

本题涉及有限维复向量空间 $V$ 上的两个可交换线性变换 $A, G$，以及 $A$ 的一个广义特征子空间 $W$。

- `IsInvariant G W`：子空间 $W$ 在 $G$ 下不变，即对任意 $x \in W$ 有 $G x \in W$。
- `IsGeneralizedEigenspace A W`：$W$ 是 $A$ 的一个广义特征子空间，即存在标量
  $\mu \in \mathbb{C}$ 使得 $W$ 等于 $A$ 关于 $\mu$ 的全广义特征子空间
  `A.genEigenspace μ ⊤`（在 Mathlib 中它由 $\bigcup_{k \in \mathbb{N}} \ker (A - \mu I)^k$ 给出）。

关于 $\mu$ 的说明：当 $\mu$ 不是 $A$ 的特征值时，`A.genEigenspace μ ⊤ = ⊥`。
因此本定义允许把 $W = \bot$ 也视作“广义特征子空间”；这不会改变本题两个小问的真假：
第 5-1 问对 $W = \bot$ 同样成立，而第 5-2 问的反例取的是 $W = V$（非零子空间）。
-/

/-- 线性变换 `G` 保持子空间 `W` 不变：对任意 `x ∈ W`，都有 `G x ∈ W`。 -/
def IsInvariant {V : Type*} [AddCommGroup V] [Module ℂ V]
    (G : Module.End ℂ V) (W : Submodule ℂ V) : Prop :=
  ∀ x ∈ W, G x ∈ W

/-- `W` 是线性变换 `A` 的一个广义特征子空间：存在 `μ : ℂ`，使得 `W` 等于 `A` 关于
`μ` 的全广义特征子空间 `A.genEigenspace μ ⊤`，其中
`A.genEigenspace μ ⊤ = ⨆ k : ℕ, LinearMap.ker ((A - μ • 1) ^ k)`。
当 `μ` 不是 `A` 的特征值时，该子空间为 `⊥`。 -/
def IsGeneralizedEigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (W : Submodule ℂ V) : Prop :=
  ∃ μ : ℂ, W = A.genEigenspace μ ⊤

end

end awesome_exams.ma111.midterm.y2020_spring.p5
