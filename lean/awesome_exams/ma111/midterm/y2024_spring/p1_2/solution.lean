module

public import awesome_exams.ma111.midterm.y2024_spring.p1_2.statement

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2024_spring.p1_2

universe u

public section

/-- 标准 $n$ 维空间 `std K n` 的维数等于 $n$。 -/
private lemma finrank_std (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (std K n).carrier = n := by
  change Module.finrank K (Fin n → K) = n
  exact Module.finrank_fin_fun (R := K) (n := n)

/-- 2024 春 高等代数 II 期中 一 1-2：对任意域 `K`，关系 `rel K` 由不变量
`invariant K p = dim V - dim W` 完全决定（`rel K p q ↔ invariant K p = invariant K q`）；
`rep K z` 的不变量为 $z$，且每个 $p \in S \times S$ 都与其代表元
`rep K (invariant K p)` 等价。 -/
theorem p1_2 : p1_2_stmt.{u} := by
  intro K _
  -- (1) 不变量完全分类等价关系
  have hrel : ∀ p q : S K × S K, rel K p q ↔ invariant K p = invariant K q := by
    intro p q
    constructor
    · -- 若 `p ~ q`，则 `dim V + dim W' = dim V' + dim W`，从而两类不变量相等
      intro h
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
    · -- 若两类不变量相等，则 `dim V + dim W' = dim V' + dim W`，由有限维同构判别得 `p ~ q`
      intro hinv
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
  -- (2) `rep K z` 的不变量恰为 `z`
  have hrep_inv : ∀ z : ℤ, invariant K (rep K z) = z := by
    intro z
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
  -- (3) 每个 `p` 都与代表元 `rep K (invariant K p)` 等价
  refine ⟨hrel, hrep_inv, ?_⟩
  intro p
  exact (hrel p (rep K (invariant K p))).mpr (hrep_inv (invariant K p)).symm

end

end awesome_exams.ma111.midterm.y2024_spring.p1_2
