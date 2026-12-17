module

public import awesome_exams.ma111.midterm.y2022_spring.p1_c.statement
import Mathlib.LinearAlgebra.Dimension.Finite

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2022_spring.p1_c

open Module

public section

theorem p1_c : p1_c_stmt := by
  intro K _ V _ _ _ N hpos hN
  constructor
  · -- → IsCyclicEnd N → HasSingleJordanBlock N
    rintro ⟨v, hcyc⟩
    classical
    -- minimal positive k with N^k v = 0
    have hex : ∃ k : ℕ, 0 < k ∧ (N ^ k) v = 0 := by
      rcases hN with ⟨m, hmpos, hm⟩
      exact ⟨m, hmpos, by rw [hm]; rfl⟩
    let k := Nat.find hex
    have hk : 0 < k ∧ (N ^ k) v = 0 := Nat.find_spec hex
    have hkpos : 0 < k := hk.1
    have hkv : (N ^ k) v = 0 := hk.2
    have hkmin : ∀ m < k, ¬ (0 < m ∧ (N ^ m) v = 0) := by
      intro m hm
      exact Nat.find_min hex hm
    -- v ≠ 0
    have hv : v ≠ 0 := by
      intro hv0
      have hne0 : ∃ x : V, x ≠ 0 := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      rcases hne0 with ⟨x, hx⟩
      have hzero : ∀ i : ℕ, (N ^ i) v = 0 := by
        intro i; rw [hv0]; simp
      have hle : Submodule.span K (Set.range (fun i : ℕ => (N ^ i) v)) ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro y ⟨i, rfl⟩
        change (N ^ i) v ∈ (⊥ : Submodule K V)
        rw [hzero i]
        exact Submodule.zero_mem _
      have htop : (⊤ : Submodule K V) ≤ ⊥ := by
        rw [← hcyc]
        exact hle
      have hxbot : x ∈ (⊥ : Submodule K V) := htop Submodule.mem_top
      exact hx ((Submodule.mem_bot K).mp hxbot)
    -- hprev: N^(k-1) v ≠ 0
    have hprev : (N ^ (k - 1)) v ≠ 0 := by
      intro hz
      by_cases h0 : k - 1 = 0
      · have hk1 : k = 1 := by omega
        rw [h0, pow_zero, one_apply_eq_self] at hz
        exact hv hz
      · exact hkmin (k - 1) (by omega) ⟨by omega, hz⟩
    let f : Fin k → V := fun i => (N ^ (i : ℕ)) v
    have hpow : ∀ (a b : ℕ), (N ^ a) ((N ^ b) v) = (N ^ (a + b)) v := by
      intro a b
      rw [← mul_apply_eq_comp, ← pow_add]
    have hNstep : ∀ a : ℕ, N ((N ^ a) v) = (N ^ (a + 1)) v := by
      intro a
      rw [← mul_apply_eq_comp, ← pow_succ']
    have hzero : ∀ e : ℕ, k ≤ e → (N ^ e) v = 0 := by
      intro e he
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
      rw [show k + d = d + k by omega, pow_add, mul_apply_eq_comp, hkv]
      simp
    -- linear independence of f
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro c hcsum
      by_contra hne
      push Not at hne
      obtain ⟨i0, hi0⟩ := hne
      let S : Finset (Fin k) := Finset.univ.filter (fun i => c i ≠ 0)
      have hS : S.Nonempty := ⟨i0, by simp [S, hi0]⟩
      obtain ⟨j, hjS, hjmin⟩ := Finset.exists_min_image S (fun i : Fin k => (i : ℕ)) hS
      have hcj : c j ≠ 0 := by simpa [S] using hjS
      have hczero : ∀ i : Fin k, (i : ℕ) < (j : ℕ) → c i = 0 := by
        intro i hi
        by_contra hci
        have hiS : i ∈ S := by simp [S, hci]
        have hle : (j : ℕ) ≤ (i : ℕ) := hjmin i hiS
        omega
      have hsum' : (N ^ (k - 1 - (j : ℕ))) (∑ i : Fin k, c i • f i) = 0 := by
        rw [hcsum]; simp
      rw [map_sum] at hsum'
      simp only [map_smul, f, hpow] at hsum'
      have hsingle : ∑ i : Fin k, c i • (N ^ (k - 1 - (j : ℕ) + (i : ℕ))) v
          = c j • (N ^ (k - 1)) v := by
        rw [Finset.sum_eq_single j]
        · congr 1
          have : k - 1 - (j : ℕ) + (j : ℕ) = k - 1 := by omega
          rw [this]
        · intro b _ hbj
          by_cases hlt : (b : ℕ) < (j : ℕ)
          · rw [hczero b hlt]; simp
          · have hgt : (j : ℕ) < (b : ℕ) := by
              have : (b : ℕ) ≠ (j : ℕ) := fun h => hbj (Fin.ext h)
              omega
            have hge : k ≤ k - 1 - (j : ℕ) + (b : ℕ) := by omega
            rw [hzero _ hge]; simp
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsingle] at hsum'
      rcases smul_eq_zero.mp hsum' with hc0 | h0
      · exact hcj hc0
      · exact hprev h0
    -- spanning
    have hspanf : Submodule.span K (Set.range f) = ⊤ := by
      apply top_unique
      rw [← hcyc]
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      change (N ^ i) v ∈ Submodule.span K (Set.range f)
      by_cases hi : i < k
      · exact Submodule.subset_span (Set.mem_range_self (⟨i, hi⟩ : Fin k))
      · have hge : k ≤ i := Nat.le_of_not_lt hi
        rw [hzero i hge]
        exact Submodule.zero_mem _
    let B : Module.Basis (Fin k) K V := Module.Basis.mk hli (by rw [hspanf])
    have hkdim : Module.finrank K V = k := by
      simpa using Module.finrank_eq_card_basis B
    -- reverse basis
    let e : Fin (k - 1 + 1) ≃ Fin k :=
      { toFun := fun i => ⟨k - 1 - (i : ℕ), by omega⟩
        invFun := fun j => ⟨k - 1 - (j : ℕ), by omega⟩
        left_inv := fun i => by
          apply Fin.ext
          dsimp only
          omega
        right_inv := fun j => by
          apply Fin.ext
          dsimp only
          omega }
    let b : Module.Basis (Fin (k - 1 + 1)) K V := B.reindex e.symm
    have hb_apply : ∀ i : Fin (k - 1 + 1), b i = (N ^ (k - 1 - (i : ℕ))) v := by
      intro i
      simp [b, B, f, e, Module.Basis.reindex_apply]
    have hb0 : N (b 0) = 0 := by
      have h0 : b 0 = (N ^ (k - 1)) v := by
        have := hb_apply 0
        simpa using this
      rw [h0, hNstep]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, hkv]
    have hbcond : ∀ i : Fin (k - 1), N (b i.succ) = b i.castSucc := by
      intro i
      rw [hb_apply i.succ, hNstep, hb_apply i.castSucc]
      simp only [Fin.val_succ, Fin.val_castSucc]
      have hA : k - 1 - ((i : ℕ) + 1) + 1 = k - 1 - (i : ℕ) := by omega
      rw [hA]
    refine ⟨k - 1, ?_, b, hb0, hbcond⟩
    rw [hkdim]
    omega
  · -- ← HasSingleJordanBlock N → IsCyclicEnd N
    rintro ⟨n, hn, b, hb0, hb⟩
    refine ⟨b (Fin.last n), ?_⟩
    have hchain : ∀ i : ℕ, i ≤ n → (N ^ i) (b (Fin.last n)) = b ⟨n - i, by omega⟩ := by
      intro i hi
      induction i with
      | zero =>
          simp only [pow_zero, one_apply_eq_self]
          congr 1
      | succ i ih =>
          have hi' : i ≤ n := Nat.le_of_succ_le hi
          have hlt : i < n := Nat.lt_of_succ_le hi
          rw [pow_succ', mul_apply_eq_comp, ih hi']
          have h1 : (⟨n - i, by omega⟩ : Fin (n + 1)) = (⟨n - i - 1, by omega⟩ : Fin n).succ := by
            apply Fin.ext
            simp only [Fin.val_succ]
            omega
          rw [h1, hb ⟨n - i - 1, by omega⟩]
          congr 1
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    have hjle : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
    have hidx : (⟨n - (n - (j : ℕ)), by omega⟩ : Fin (n + 1)) = j := by
      apply Fin.ext
      dsimp only
      omega
    have h := hchain (n - (j : ℕ)) (Nat.sub_le _ _)
    rw [hidx] at h
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self (n - (j : ℕ)))


end

end awesome_exams.ma111.midterm.y2022_spring.p1_c
