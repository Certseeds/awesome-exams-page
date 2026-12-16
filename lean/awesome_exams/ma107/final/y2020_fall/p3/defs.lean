module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.final.y2020_fall.p3

@[expose] public section

/-- 一个域 `K` 上的向量空间 `V` 的子集 `S` 是子空间，当且仅当它包含零向量，并且对向量加法
与数乘封闭。 -/
def IsSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : Set V) : Prop :=
  (0 : V) ∈ S ∧
    (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧
    (∀ a : K, ∀ x ∈ S, a • x ∈ S)

/-- 加法交换群中两个子集的集合论和 `S + T = {s + t | s ∈ S, t ∈ T}`。 -/
def setSum {V : Type*} [AddCommGroup V] (S T : Set V) : Set V :=
  {x | ∃ s ∈ S, ∃ t ∈ T, s + t = x}

end

end awesome_exams.ma107.final.y2020_fall.p3
