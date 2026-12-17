module

public import awesome_exams.ma111.midterm.y2024_spring.p1_4.statement

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2024_spring.p1_4

open scoped TensorProduct

universe u

public section

/-- 标准 $n$ 维空间 `std K n` 的维数等于 $n$。 -/
private lemma finrank_std (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (std K n).carrier = n := by
  change Module.finrank K (Fin n → K) = n
  exact Module.finrank_fin_fun (R := K) (n := n)

/-- `rel K p q` 当且仅当 `p`、`q` 的不变量相等；等价于
$\dim_k p.1 + \dim_k q.2 = \dim_k q.1 + \dim_k p.2$。 -/
private lemma rel_iff_invariant (K : Type u) [Field K] (p q : S K × S K) :
    rel K p q ↔ invariant K p = invariant K q := by
  constructor
  · intro h
    rcases h with ⟨e⟩
    have hdim : Module.finrank K p.1.carrier + Module.finrank K q.2.carrier =
        Module.finrank K q.1.carrier + Module.finrank K p.2.carrier := by
      have h := e.finrank_eq
      change Module.finrank K (p.1.carrier × q.2.carrier) =
        Module.finrank K (q.1.carrier × p.2.carrier) at h
      simpa only [Module.finrank_prod] using h
    have hdimz : (Module.finrank K p.1.carrier : ℤ) + (Module.finrank K q.2.carrier : ℤ) =
        (Module.finrank K q.1.carrier : ℤ) + (Module.finrank K p.2.carrier : ℤ) := by
      exact_mod_cast hdim
    unfold invariant
    omega
  · intro hinv
    unfold invariant at hinv
    have hdimz : (Module.finrank K p.1.carrier : ℤ) + (Module.finrank K q.2.carrier : ℤ) =
        (Module.finrank K q.1.carrier : ℤ) + (Module.finrank K p.2.carrier : ℤ) := by
      omega
    have hdim : Module.finrank K p.1.carrier + Module.finrank K q.2.carrier =
        Module.finrank K q.1.carrier + Module.finrank K p.2.carrier := by
      exact_mod_cast hdimz
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    change Module.finrank K (p.1.carrier × q.2.carrier) =
      Module.finrank K (q.1.carrier × p.2.carrier)
    simp only [Module.finrank_prod]
    exact hdim

/-- 区分代表元 `rep K z` 的不变量恰为 $z$。 -/
private lemma invariant_rep (K : Type u) [Field K] (z : ℤ) :
    invariant K (rep K z) = z := by
  by_cases hz : 0 ≤ z
  · have hrep : rep K z = (std K z.toNat, std K 0) := by
      unfold rep
      exact ite_eq_left hz
    have h1 : Module.finrank K (rep K z).1.carrier = z.toNat := by
      rw [hrep]
      exact finrank_std K z.toNat
    have h0 : Module.finrank K (rep K z).2.carrier = 0 := by
      rw [hrep]
      exact finrank_std K 0
    unfold invariant
    rw [h1, h0, Int.toNat_of_nonneg hz]
    simp
  · have hrep : rep K z = (std K 0, std K (-z).toNat) := by
      unfold rep
      exact ite_eq_right hz
    have h0 : Module.finrank K (rep K z).1.carrier = 0 := by
      rw [hrep]
      exact finrank_std K 0
    have h1 : Module.finrank K (rep K z).2.carrier = (-z).toNat := by
      rw [hrep]
      exact finrank_std K (-z).toNat
    unfold invariant
    rw [h0, h1, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -z)]
    simp

/-- 不变量对 `tensorPair` 可乘：`invariant K (tensorPair K p q)
= invariant K p * invariant K q`。证明中用到张量积维数公式
$\dim_k (V \otimes W) = \dim_k V \cdot \dim_k W$（`Module.finrank_tensorProduct`）。 -/
private lemma invariant_tensorPair (K : Type u) [Field K] (p q : S K × S K) :
    invariant K (tensorPair K p q) = invariant K p * invariant K q := by
  unfold invariant tensorPair
  change ((Module.finrank K ((p.1.carrier ⊗[K] q.1.carrier) ×
        (p.2.carrier ⊗[K] q.2.carrier)) : ℤ) -
      (Module.finrank K ((p.1.carrier ⊗[K] q.2.carrier) ×
        (q.1.carrier ⊗[K] p.2.carrier)) : ℤ)) =
    ((Module.finrank K p.1.carrier : ℤ) - (Module.finrank K p.2.carrier : ℤ)) *
      ((Module.finrank K q.1.carrier : ℤ) - (Module.finrank K q.2.carrier : ℤ))
  rw [Module.finrank_prod, Module.finrank_prod]
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct]
  push_cast
  ring

/-- 2024 春 高等代数 II 期中 一 1-4：`tensorPair` 关于 `rel` 的替换不变性
（well-defined），不变量在张量积下相乘，以及用 1-2 的区分代表元 `rep`
给出的显式描述（商上映射在代表元层面为整数乘法）。 -/
theorem p1_4 : p1_4_stmt.{u} := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro p p' q q' hp hq
    have hp' : invariant K p = invariant K p' := (rel_iff_invariant K p p').mp hp
    have hq' : invariant K q = invariant K q' := (rel_iff_invariant K q q').mp hq
    refine (rel_iff_invariant K (tensorPair K p q) (tensorPair K p' q')).mpr ?_
    rw [invariant_tensorPair, invariant_tensorPair, hp', hq']
  · intro p q
    exact invariant_tensorPair K p q
  · intro p q
    refine (rel_iff_invariant K (tensorPair K p q)
      (rep K (invariant K p * invariant K q))).mpr ?_
    rw [invariant_tensorPair, invariant_rep]

end

end awesome_exams.ma111.midterm.y2024_spring.p1_4
