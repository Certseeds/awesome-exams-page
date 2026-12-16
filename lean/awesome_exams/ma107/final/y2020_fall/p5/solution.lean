module

public import awesome_exams.ma107.final.y2020_fall.p5.statement
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Hessenberg.Charpoly
import Mathlib.Tactic.Linter.Style

set_option linter.style.header false

/-!
# 2020 秋 高等代数 I 期末 第 5 题：解答

设 `V` 是域 `K` 上的 `n` 维线性空间，`A : V →ₗ[K] V`，`α ∈ V`。

- `p5_1`：取最小的 `m` 使 `α, Aα, …, A^m α` 线性相关（`m ≤ n`），则 `α, …, A^{m-1}α`
  线性无关且 `A^m α` 可由它们线性表出。
- `p5_2`：由 5-1 的循环关系直接验证 `M` 对 `A` 不变，并逐列求出 `A|_M` 的友矩阵 `B`。
- `p5_3`：友矩阵的特征多项式 `|λI - B| = λ^k - a_{k-1}λ^{k-1} - ⋯ - a_0`。
- `p5_4`：Cayley–Hamilton 定理（Mathlib 的 `LinearMap.aeval_self_charpoly`）。
-/

namespace awesome_exams.ma107.final.y2020_fall.p5

open scoped Matrix
open Polynomial

public section

/-- 第 5-1 题：存在 `k ∈ [1, n]` 与 `a : Fin k → K`，使 `α, Aα, …, A^{k-1}α` 线性无关且
`A^k α = ∑_i a_i A^i α`。

证明：令 `m` 为最小的使 `α, Aα, …, A^m α` 线性相关的自然数（因 `n+1 > dim V` 而存在，
且 `m ≤ n`）；由 `α ≠ 0` 得 `m ≥ 1`，由最小性得 `α, …, A^{m-1}α` 线性无关。取线性相关的
关系 `∑_{i≤m} g_i A^i α = 0`；若 `g_m = 0` 则与最小性矛盾，故 `g_m ≠ 0`，从而
`A^m α = ∑_{i<m} (-g_m⁻¹ g_i) A^i α`。 -/
theorem p5_1 : p5_1_stmt := by
  intro K V _ _ _ _ A α hα
  classical
  have hP_n : ¬ LinearIndependent K (fun i : Fin (Module.finrank K V + 1) => (A ^ (i : ℕ)) α) := by
    intro hli
    have hle : Module.finrank K V + 1 ≤ Module.finrank K V := by
      simpa using hli.fintype_card_le_finrank
    omega
  have hex : ∃ m : ℕ, ¬ LinearIndependent K (fun i : Fin (m + 1) => (A ^ (i : ℕ)) α) :=
    ⟨Module.finrank K V, hP_n⟩
  let m := Nat.find hex
  have hspec : ¬ LinearIndependent K (fun i : Fin (m + 1) => (A ^ (i : ℕ)) α) := Nat.find_spec hex
  have hmin : ∀ j : ℕ, j < m → LinearIndependent K (fun i : Fin (j + 1) => (A ^ (i : ℕ)) α) := by
    intro j hj
    by_contra h
    exact Nat.find_min hex hj h
  have hm_le : m ≤ Module.finrank K V := Nat.find_min' hex hP_n
  have hm1 : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    have hm0' : m + 1 = 1 := by omega
    rw [hm0'] at hspec
    have hli : LinearIndependent K (fun i : Fin 1 => (A ^ (i : ℕ)) α) := by
      rw [linearIndependent_unique_iff]
      simpa using hα
    exact hspec hli
  have hind : LinearIndependent K (fun i : Fin m => (A ^ (i : ℕ)) α) := by
    have h1 := hmin (m - 1) (by omega)
    rwa [Nat.sub_add_cancel hm1] at h1
  obtain ⟨g, hgsum, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hspec
  let S : V := ∑ i : Fin m, g i.castSucc • (A ^ (i : ℕ)) α
  have hsplit : g (Fin.last m) • (A ^ (m : ℕ)) α + S = 0 := by
    rw [← hgsum, Fin.sum_univ_castSucc]
    simp only [S, Fin.val_castSucc, Fin.val_last]
    rw [add_comm]
  have hg_last : g (Fin.last m) ≠ 0 := by
    intro h0
    have hS : S = 0 := by simpa [h0] using hsplit
    have hzero : ∀ i : Fin m, g i.castSucc = 0 :=
      (Fintype.linearIndependent_iff.mp hind) (fun i => g i.castSucc) (by simpa [S] using hS)
    rcases Fin.eq_castSucc_or_eq_last i0 with ⟨i, hi⟩ | hi
    · exact hi0 (by rw [hi]; exact hzero i)
    · exact hi0 (by rw [hi]; exact h0)
  refine ⟨m, fun i => -(g (Fin.last m))⁻¹ * g i.castSucc, hm1, hm_le, hind, ?_⟩
  have hmul : g (Fin.last m) • (A ^ m) α = -S := by
    exact eq_neg_of_add_eq_zero_left hsplit
  calc (A ^ m) α = (g (Fin.last m))⁻¹ • (g (Fin.last m) • (A ^ m) α) := by
        rw [inv_smul_smul₀ hg_last]
    _ = (g (Fin.last m))⁻¹ • (-S) := by rw [hmul]
    _ = ∑ i : Fin m, (-(g (Fin.last m))⁻¹ * g i.castSucc) • (A ^ (i : ℕ)) α := by
        simp [S, Finset.smul_sum, smul_smul, neg_smul, Finset.sum_neg_distrib]

/-- 第 5-2 题：`M = ⟨α, Aα, …, A^{k-1}α⟩` 是 `A`-不变子空间，且 `A|_M` 在基
`α, Aα, …, A^{k-1}α` 下的矩阵是友矩阵 `companionMatrix a`。

- 不变性：对生成元 `A^j α`（`j < k`），若 `j + 1 < k` 则 `A(A^j α) = A^{j+1}α` 仍是生成元；
  否则 `j = k - 1`，由 `A^k α = ∑ a_i A^i α` 得 `A(A^{k-1}α) = ∑ a_i A^i α ∈ M`；再对线性组合
  用 `Submodule.span_induction` 推广。
- 矩阵：同理逐列验证 `A(A^j α) = ∑_i B_{ij} A^i α`：非末列时 `B_{ij}` 在 `i = j+1` 处为 1，
  其余为 0；末列时 `B_{ij} = a_i`。 -/
theorem p5_2 : p5_2_stmt := by
  intro K V _ _ _ _ A α k a h
  unfold IsCyclicData at h
  rcases h with ⟨hk1, hk2, hind, hrel⟩
  have hmat : ∀ j : Fin k, A ((A ^ (j : ℕ)) α) =
      ∑ i : Fin k, companionMatrix a i j • ((A ^ (i : ℕ)) α) := by
    intro j
    by_cases hj : (j : ℕ) + 1 = k
    · have hpow : A ((A ^ (j : ℕ)) α) = (A ^ ((j : ℕ) + 1)) α := by
        rw [pow_succ']
        rfl
      have hlast : A ((A ^ (j : ℕ)) α) = (A ^ k) α := by
        rw [hpow, hj]
      rw [hlast, hrel]
      apply Finset.sum_congr rfl
      intro i _
      rw [show companionMatrix a i j = a i from by simp [companionMatrix, hj]]
    · have hlt : (j : ℕ) + 1 < k := by omega
      let i0 : Fin k := ⟨(j : ℕ) + 1, hlt⟩
      have hsum : (∑ i : Fin k, companionMatrix a i j • ((A ^ (i : ℕ)) α)) =
          (A ^ ((j : ℕ) + 1)) α := by
        rw [Finset.sum_eq_single i0]
        · have hB : companionMatrix a i0 j = 1 := by simp [companionMatrix, hj, i0]
          have hi0 : (i0 : ℕ) = (j : ℕ) + 1 := rfl
          simp [hB, hi0]
        · intro i _ hne
          have hne' : (i : ℕ) ≠ (j : ℕ) + 1 := by
            intro h; apply hne; exact Fin.ext h
          simp [companionMatrix, hj, hne']
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hsum, pow_succ']
      rfl
  have hinv : ∀ x ∈ cyclicSubspace A α k, A x ∈ cyclicSubspace A α k := by
    intro x hx
    rw [cyclicSubspace] at hx ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨j, rfl⟩
      rw [hmat j]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · simp
    · intro x y _ _ ihx ihy
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    · intro c x _ ih
      rw [map_smul]
      exact Submodule.smul_mem _ c ih
  exact ⟨hinv, hmat⟩

/-- 第 5-3 题：友矩阵 `B = companionMatrix a` 的特征多项式是 `X^k - ∑_i a_i X^i`。

证明：`companionMatrix a` 是上 Hessenberg 矩阵，其特征多项式由 Mathlib 的
`charpoly_eq_hessCharpoly` 化为 `hessP` 递推；对 `j ≤ m` 有 `hessP j = X^j`（因为非末列的
对角元与次对角元分别为 `X`、`1`，其余列元为 `0`），最后一步用递推公式展开末列即得。 -/
theorem p5_3 : p5_3_stmt := by
  intro K _ k a
  rcases k with _ | m
  · simp
  · let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K := companionMatrix a
    change M.charpoly = _
    have hH : M.IsUpperHessenberg := by
      rw [Matrix.isUpperHessenberg_fin_iff]
      intro i j hij
      have h1 : (j : ℕ) ≠ m := by omega
      have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [M, companionMatrix, h1, h2]
    have hgetD : ∀ (i j : Fin (m + 1)),
        (M.toArray).getD ((m + 1) * (i : ℕ) + (j : ℕ)) 0 = M i j := by
      intro i j
      have h := congrFun (congrFun (Matrix.ofArray_eq_of_getD (M.toArray)
        (Matrix.size_toArray M)) i) j
      rw [Matrix.ofArray_toArray] at h
      exact h.symm
    have hsmall : ∀ j : ℕ, j ≤ m →
        Mathlib.Tactic.Hessenberg.hessP (m + 1) M.toArray j = (X : Polynomial K) ^ j := by
      intro j hj
      induction j with
      | zero => simp [Mathlib.Tactic.Hessenberg.hessP_zero]
      | succ j ih =>
        have hj' : j ≤ m := by omega
        have hjs : j < m + 1 := by omega
        rw [Mathlib.Tactic.Hessenberg.hessP_succ]
        have hdiag : (M.toArray).getD ((m + 1) * j + j) 0 = 0 := by
          rw [hgetD ⟨j, hjs⟩ ⟨j, hjs⟩]
          show M ⟨j, hjs⟩ ⟨j, hjs⟩ = 0
          simp [M, companionMatrix]
          omega
        have hsum0 : ∑ t : Fin j, Polynomial.C ((M.toArray).getD ((m + 1) * (t : ℕ) + j) 0 *
            ∏ x ∈ Finset.Ico (t : ℕ) j, (M.toArray).getD ((m + 1) * (x + 1) + x) 0) *
            Mathlib.Tactic.Hessenberg.hessP (m + 1) M.toArray (t : ℕ) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          have ht : (t : ℕ) < j := t.isLt
          have hget : (M.toArray).getD ((m + 1) * (t : ℕ) + j) 0 = 0 := by
            rw [hgetD ⟨t, by omega⟩ ⟨j, hjs⟩]
            show M ⟨t, by omega⟩ ⟨j, hjs⟩ = 0
            have h1 : (j : ℕ) ≠ m := by omega
            have h2 : (⟨t, by omega⟩ : Fin (m + 1)).val ≠ (⟨j, hjs⟩ : Fin (m + 1)).val + 1 := by
              change (t : ℕ) ≠ j + 1
              omega
            simp [M, companionMatrix, h1, h2]
          rw [hget]
          simp
        rw [hdiag, hsum0, ih hj']
        simp [pow_succ']
    rw [Mathlib.Tactic.Hessenberg.charpoly_eq_hessCharpoly M hH]
    rw [Mathlib.Tactic.Hessenberg.hessCharpoly_eq, Mathlib.Tactic.Hessenberg.hessP_succ]
    have hlast : (M.toArray).getD ((m + 1) * m + m) 0 = a (Fin.last m) := by
      rw [show (M.toArray).getD ((m + 1) * m + m) 0 = M (Fin.last m) (Fin.last m) from
        hgetD (Fin.last m) (Fin.last m)]
      show M (Fin.last m) (Fin.last m) = a (Fin.last m)
      simp [M, companionMatrix]
    have hprod : ∀ t : Fin m,
        (∏ x ∈ Finset.Ico (t : ℕ) m, (M.toArray).getD ((m + 1) * (x + 1) + x) 0) = 1 := by
      intro t
      apply Finset.prod_eq_one
      intro x hx
      have hx' : x < m := (Finset.mem_Ico.mp hx).2
      rw [hgetD ⟨x + 1, by omega⟩ ⟨x, by omega⟩]
      change M ⟨x + 1, by omega⟩ ⟨x, by omega⟩ = 1
      have h1 : (x : ℕ) ≠ m := by omega
      simp [M, companionMatrix, h1]
    have hcol : ∀ t : Fin m, (M.toArray).getD ((m + 1) * (t : ℕ) + m) 0 = a t.castSucc := by
      intro t
      rw [show (M.toArray).getD ((m + 1) * (t : ℕ) + m) 0 = M t.castSucc (Fin.last m) from
        hgetD t.castSucc (Fin.last m)]
      show M t.castSucc (Fin.last m) = a t.castSucc
      simp [M, companionMatrix]
    have hsumrewrite : (∑ t : Fin m, Polynomial.C ((M.toArray).getD ((m + 1) * (t : ℕ) + m) 0 *
        ∏ x ∈ Finset.Ico (t : ℕ) m, (M.toArray).getD ((m + 1) * (x + 1) + x) 0) *
        Mathlib.Tactic.Hessenberg.hessP (m + 1) M.toArray (t : ℕ))
      = ∑ t : Fin m, Polynomial.C (a t.castSucc) * (X : Polynomial K) ^ (t : ℕ) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hprod t, hcol t, mul_one, hsmall t (by omega)]
    rw [hlast, hsmall m le_rfl, hsumrewrite]
    rw [Fin.sum_univ_castSucc
      (f := fun i : Fin (m + 1) => Polynomial.C (a i) * (X : Polynomial K) ^ (i : ℕ))]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]
    ring

/-- 第 5-4 题（Cayley–Hamilton）：若 `f` 是 `A` 的特征多项式，则 `f(A) = 0`。 -/
theorem p5_4 : p5_4_stmt := by
  intro K V _ _ _ _ A f hf
  subst hf
  exact LinearMap.aeval_self_charpoly A

end

end awesome_exams.ma107.final.y2020_fall.p5
