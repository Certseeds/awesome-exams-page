module

public import awesome_exams.ma111.midterm.y2022_spring.p6.statement

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Continuity.Init
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.SuccPred.Nat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2022_spring.p6

public section

universe u v

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
  {b : Module.Basis (Fin (n + 1)) K V} {N : Module.End K V}

/-- 子空间 `spanPrefix b i` 的坐标刻画：`x` 属于前 `i` 个基向量张成的子空间，
当且仅当 `x` 的所有下标 `≥ i` 的坐标为 `0`。 -/
private lemma mem_spanPrefix_iff (i : ℕ) (x : V) :
    x ∈ spanPrefix b i ↔ ∀ j : Fin (n + 1), i ≤ (j : ℕ) → b.repr x j = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      intro j hj
      have hkj : k ≠ j := by
        intro h
        rw [h] at hk
        exact not_lt.mpr hj hk
      rw [Module.Basis.repr_self]
      simp [hkj]
    · intro j _
      simp
    · intro y z hy hz ihy ihz j hj
      simp [map_add, ihy j hj, ihz j hj]
    · intro a y hy ihy j hj
      simp [map_smul, ihy j hj]
  · intro h
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : (j : ℕ) < i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · have h0 : b.repr x j = 0 := h j (by omega)
      rw [h0, zero_smul]
      exact Submodule.zero_mem _

/-- 前缀子空间关于指标单调。 -/
private lemma spanPrefix_mono {i i' : ℕ} (h : i ≤ i') :
    spanPrefix b i ≤ spanPrefix b i' := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  exact Submodule.subset_span ⟨j, lt_of_lt_of_le hj h, rfl⟩

/-- `spanPrefix b 0 = ⊥`。 -/
private lemma spanPrefix_zero : spanPrefix b 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hcoeff := (mem_spanPrefix_iff (b := b) 0 x).mp hx
  rw [← b.sum_repr x]
  apply Finset.sum_eq_zero
  intro j _
  rw [hcoeff j (Nat.zero_le _), zero_smul]

/-- `spanPrefix b (n + 1) = ⊤`。 -/
private lemma spanPrefix_top : spanPrefix b (n + 1) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  rw [mem_spanPrefix_iff]
  intro j hj
  exact absurd hj (not_le.mpr j.isLt)

/-- `N` 作用在基向量 `b j` 上仍落在前 `i - 1` 个基向量张成的子空间内。 -/
private lemma N_mem_spanPrefix (hN : IsSingleJordanBlock N b) {i : ℕ} {j : Fin (n + 1)}
    (hj : (j : ℕ) < i) : N (b j) ∈ spanPrefix b (i - 1) := by
  by_cases h0 : (j : ℕ) = 0
  · have hj0 : j = 0 := Fin.ext (by simpa using h0)
    rw [hj0, hN.1]
    exact Submodule.zero_mem _
  · have hpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero h0
    let k : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    have hkval : (k : ℕ) = (j : ℕ) - 1 := rfl
    have hjk : (k.succ : Fin (n + 1)) = j := by
      apply Fin.ext
      rw [Fin.val_succ, hkval]
      omega
    have hNj : N (b j) = b k.castSucc := by
      rw [← hjk, hN.2 k]
    rw [hNj]
    exact Submodule.subset_span ⟨k.castSucc, by simp [Fin.val_castSucc, hkval]; omega, rfl⟩

/-- 不变子空间条件下，映射 `N` 把 `spanPrefix b i` 映入 `spanPrefix b (i - 1)`。 -/
private lemma map_spanPrefix_le (hN : IsSingleJordanBlock N b) (i : ℕ) :
    Submodule.map N (spanPrefix b i) ≤ spanPrefix b (i - 1) := by
  unfold spanPrefix
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ⟨j, hj, rfl⟩
  exact N_mem_spanPrefix hN hj

/-- 关键引理：若 `W` 是不变子空间，`w ∈ W ∩ spanPrefix b (t + 1)` 且 `w` 的第 `t` 个坐标非零，
则 `spanPrefix b (t + 1) ≤ W`。 -/
private lemma prefix_le_of_coeff_ne_zero (hN : IsSingleJordanBlock N b) :
    ∀ (t : ℕ) (ht : t < n + 1) (W : Submodule K V), IsInvariant N W → ∀ (w : V),
      w ∈ W → w ∈ spanPrefix b (t + 1) → b.repr w ⟨t, ht⟩ ≠ 0 →
      spanPrefix b (t + 1) ≤ W := by
  intro t
  induction t with
  | zero =>
    intro ht W hW w hwW hw hc
    let c0 : K := b.repr w 0
    have hc0 : c0 ≠ 0 := by
      have h0 : (⟨0, ht⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
      have hc' : b.repr w (0 : Fin (n + 1)) ≠ 0 := by rwa [h0] at hc
      exact hc'
    have hsum : ∑ j : Fin (n + 1), b.repr w j • b j = c0 • b 0 := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · intro j _ hj
        have h1 : 1 ≤ (j : ℕ) := by
          have hne : (j : ℕ) ≠ 0 := by
            intro h
            apply hj
            exact Fin.ext (by simpa using h)
          omega
        have hz := (mem_spanPrefix_iff (b := b) 1 w).mp hw j h1
        rw [hz, zero_smul]
      · intro h0mem
        exact absurd (Finset.mem_univ _) h0mem
    have hw_eq : w = c0 • b 0 := (b.sum_repr w).symm.trans hsum
    have hb0W : b 0 ∈ W := by
      have hmem : c0⁻¹ • w ∈ W := W.smul_mem c0⁻¹ hwW
      have heq : c0⁻¹ • w = b 0 := by
        rw [hw_eq, inv_smul_smul₀ hc0]
      rwa [heq] at hmem
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    have hm0 : m = 0 := by
      apply Fin.ext
      have hm' : (m : ℕ) < 1 := by simpa using hm
      simpa using (Nat.lt_one_iff.mp hm' : (m : ℕ) = 0)
    rw [hm0]
    exact hb0W
  | succ t ih =>
    intro ht W hW w hwW hw hc
    have htn : t < n := by omega
    have ht' : t < n + 1 := by omega
    let j : Fin (n + 1) := ⟨t + 1, ht⟩
    let k : Fin n := ⟨t, htn⟩
    have hjk : k.succ = j := Fin.ext (by simp [k, j])
    have hkcast : k.castSucc = (⟨t, ht'⟩ : Fin (n + 1)) :=
      Fin.ext (by simp [k])
    let c : K := b.repr w j
    have hc' : c ≠ 0 := hc
    let y : V := w - c • b j
    have hw_split : w = y + c • b j := by
      rw [show y = w - c • b j from rfl]
      abel
    have hy_mem : y ∈ spanPrefix b (t + 1) := by
      rw [mem_spanPrefix_iff]
      intro m hm
      have hrepr : b.repr y m = b.repr w m - c * (if j = m then (1 : K) else 0) := by
        rw [show y = w - c • b j from rfl, map_sub, map_smul, Module.Basis.repr_self,
          Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rw [hrepr]
      by_cases hjm : j = m
      · have hwj : b.repr w m = c := by rw [← hjm]
        rw [hwj]
        simp [hjm]
      · have hwm : b.repr w m = 0 := by
          have hm' : t + 2 ≤ (m : ℕ) := by
            have hmne : (m : ℕ) ≠ t + 1 := by
              intro h
              apply hjm
              apply Fin.ext
              have hjv : (j : ℕ) = t + 1 := rfl
              omega
            omega
          exact (mem_spanPrefix_iff (b := b) (t + 2) w).mp hw m hm'
        rw [hwm]
        simp [hjm]
    have hNy_mem : N y ∈ spanPrefix b t := by
      have hmap : Submodule.map N (spanPrefix b (t + 1)) ≤ spanPrefix b (t + 1 - 1) :=
        map_spanPrefix_le hN (t + 1)
      have hmem : N y ∈ Submodule.map N (spanPrefix b (t + 1)) := ⟨y, hy_mem, rfl⟩
      simpa using hmap hmem
    have hNj : N (b j) = b (⟨t, ht'⟩ : Fin (n + 1)) := by
      rw [← hjk, hN.2 k, hkcast]
    have hNw_eq : N w = N y + c • b (⟨t, ht'⟩ : Fin (n + 1)) := by
      calc N w = N (y + c • b j) := by rw [hw_split]
        _ = N y + N (c • b j) := by rw [map_add]
        _ = N y + c • N (b j) := by rw [map_smul]
        _ = N y + c • b (⟨t, ht'⟩ : Fin (n + 1)) := by rw [hNj]
    have hNw_mem : N w ∈ spanPrefix b (t + 1) := by
      rw [hNw_eq]
      have h1 : N y ∈ spanPrefix b (t + 1) := spanPrefix_mono (Nat.le_succ t) hNy_mem
      have h2 : b (⟨t, ht'⟩ : Fin (n + 1)) ∈ spanPrefix b (t + 1) :=
        Submodule.subset_span ⟨⟨t, ht'⟩, by simp, rfl⟩
      exact Submodule.add_mem _ h1 (Submodule.smul_mem _ c h2)
    have hNw_coeff : b.repr (N w) (⟨t, ht'⟩ : Fin (n + 1)) ≠ 0 := by
      have h1 : b.repr (N y) (⟨t, ht'⟩ : Fin (n + 1)) = 0 :=
        (mem_spanPrefix_iff (b := b) t (N y)).mp hNy_mem ⟨t, ht'⟩ le_rfl
      have h2 : b.repr (b (⟨t, ht'⟩ : Fin (n + 1))) (⟨t, ht'⟩ : Fin (n + 1)) = 1 := by
        rw [Module.Basis.repr_self]
        simp
      have hcoeff : b.repr (N w) (⟨t, ht'⟩ : Fin (n + 1)) = c := by
        rw [hNw_eq, map_add, Finsupp.add_apply, h1, zero_add, map_smul, Finsupp.smul_apply,
          h2, smul_eq_mul, mul_one]
      rw [hcoeff]
      exact hc'
    have hle : spanPrefix b (t + 1) ≤ W :=
      ih ht' W hW (N w) (hW w hwW) hNw_mem hNw_coeff
    have hyW : y ∈ W := hle hy_mem
    have hbjW : b j ∈ W := by
      have hsub : w - y ∈ W := W.sub_mem hwW hyW
      have heq : w - y = c • b j := by
        rw [show y = w - c • b j from rfl]
        abel
      rw [heq] at hsub
      have hmem : c⁻¹ • (c • b j) ∈ W := W.smul_mem c⁻¹ hsub
      have heq' : c⁻¹ • (c • b j) = b j := inv_smul_smul₀ hc' (b j)
      rwa [heq'] at hmem
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    by_cases hlt : (m : ℕ) < t + 1
    · exact hle (Submodule.subset_span ⟨m, hlt, rfl⟩)
    · have hm' : (m : ℕ) < t + 1 + 1 := by simpa using hm
      have hmj : m = j := by
        apply Fin.ext
        have hm_eq : (m : ℕ) = t + 1 := by omega
        change (m : ℕ) = (j : ℕ)
        rw [show (j : ℕ) = t + 1 from rfl]
        exact hm_eq
      rw [hmj]
      exact hbjW

/-- 第 6-1 题：包含最高基向量 `b (Fin.last n)` 的不变子空间是全空间。 -/
theorem p6_1 : p6_1_stmt.{u, v} := by
  intro K _ V _ _ n b N hN W hW hb
  have hlast_eq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n :=
    Fin.ext (by simp [Fin.val_last])
  have hcoeff : b.repr (b (Fin.last n)) (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ 0 := by
    rw [← hlast_eq, Module.Basis.repr_self]
    simp
  have hmem : b (Fin.last n) ∈ spanPrefix b (n + 1) :=
    Submodule.subset_span ⟨Fin.last n, by simp [Fin.val_last], rfl⟩
  have hle : spanPrefix b (n + 1) ≤ W :=
    prefix_le_of_coeff_ne_zero (b := b) (N := N) hN n (Nat.lt_succ_self n) W hW
      (b (Fin.last n)) hb hmem hcoeff
  rw [spanPrefix_top (b := b)] at hle
  exact top_unique hle

/-- 第 6-2 题：任一非零的不变子空间都包含最低基向量 `b 0`。 -/
theorem p6_2 : p6_2_stmt.{u, v} := by
  intro K _ V _ _ n b N hN W hW hWne
  rw [Submodule.ne_bot_iff] at hWne
  obtain ⟨w, hwW, hwne⟩ := hWne
  have hrepr_ne : b.repr w ≠ 0 := by
    intro h
    apply hwne
    rw [← b.sum_repr w]
    simp [h]
  let S : Finset (Fin (n + 1)) := (b.repr w).support
  have hSne : S.Nonempty := Finsupp.support_nonempty_iff.mpr hrepr_ne
  let t : Fin (n + 1) := S.max' hSne
  have htS : t ∈ S := Finset.max'_mem S hSne
  have hc : b.repr w t ≠ 0 := Finsupp.mem_support_iff.mp htS
  have hmax : ∀ j ∈ S, j ≤ t := fun j hj => Finset.le_max' S j hj
  have hw_mem : w ∈ spanPrefix b (t.val + 1) := by
    rw [mem_spanPrefix_iff]
    intro j hj
    by_contra hne
    have hjS : j ∈ S := Finsupp.mem_support_iff.mpr hne
    have hjle : j ≤ t := hmax j hjS
    rw [Fin.le_def] at hjle
    omega
  have hcoeff : b.repr w (⟨t.val, t.isLt⟩ : Fin (n + 1)) ≠ 0 := by
    have heta : (⟨t.val, t.isLt⟩ : Fin (n + 1)) = t := Fin.eta t t.isLt
    rw [heta]
    exact hc
  have hle : spanPrefix b (t.val + 1) ≤ W :=
    prefix_le_of_coeff_ne_zero (b := b) (N := N) hN t.val t.isLt W hW w hwW hw_mem hcoeff
  exact hle (Submodule.subset_span ⟨0, by simp, rfl⟩)

/-- 第 6-3 题：`V` 不能分解为两个非零不变子空间的直和。 -/
theorem p6_3 : p6_3_stmt.{u, v} := by
  intro K _ V _ _ n b N hN h
  obtain ⟨U, W, hU, hW, hUne, hWne, hcompl⟩ := h
  have hb0U : b 0 ∈ U := p6_2 K V n b N hN U hU hUne
  have hb0W : b 0 ∈ W := p6_2 K V n b N hN W hW hWne
  have hmem : b 0 ∈ U ⊓ W := ⟨hb0U, hb0W⟩
  rw [hcompl.inf_eq_bot] at hmem
  have hzero : b 0 = 0 := by simpa using hmem
  exact (b.ne_zero 0) hzero

/-- 第 6-4 题：不变子空间恰为前缀子空间 `spanPrefix b i`（`0 ≤ i ≤ n + 1`）。 -/
theorem p6_4 : p6_4_stmt.{u, v} := by
  intro K _ V _ _ n b N hN
  classical
  constructor
  · intro i _ x hx
    have h1 : N x ∈ Submodule.map N (spanPrefix b i) := ⟨x, hx, rfl⟩
    have h2 : Submodule.map N (spanPrefix b i) ≤ spanPrefix b (i - 1) :=
      map_spanPrefix_le (b := b) (N := N) hN i
    have h3 : spanPrefix b (i - 1) ≤ spanPrefix b i := spanPrefix_mono (Nat.sub_le i 1)
    exact h3 (h2 h1)
  · intro W hW
    by_cases hWbot : W = ⊥
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [hWbot, spanPrefix_zero]
    · obtain ⟨w0, hw0W, hw0ne⟩ := (Submodule.ne_bot_iff W).mp hWbot
      let T : Finset (Fin (n + 1)) :=
        Finset.univ.filter (fun j => ∃ w ∈ W, b.repr w j ≠ 0)
      have hTne : T.Nonempty := by
        have hrepr_ne : b.repr w0 ≠ 0 := by
          intro h
          apply hw0ne
          rw [← b.sum_repr w0]
          simp [h]
        have hS : (b.repr w0).support.Nonempty := Finsupp.support_nonempty_iff.mpr hrepr_ne
        obtain ⟨j, hj⟩ := hS
        refine ⟨j, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, w0, hw0W, Finsupp.mem_support_iff.mp hj⟩
      let t : Fin (n + 1) := T.max' hTne
      have htT : t ∈ T := Finset.max'_mem T hTne
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at htT
      obtain ⟨w, hwW, hwc⟩ := htT
      have hTmax : ∀ j ∈ T, j ≤ t := fun j hj => Finset.le_max' T j hj
      have hw_mem : w ∈ spanPrefix b (t.val + 1) := by
        rw [mem_spanPrefix_iff]
        intro j hj
        by_contra hne
        have hjT : j ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, w, hwW, hne⟩
        have hjle : j ≤ t := hTmax j hjT
        rw [Fin.le_def] at hjle
        omega
      have hcoeff : b.repr w (⟨t.val, t.isLt⟩ : Fin (n + 1)) ≠ 0 := by
        have heta : (⟨t.val, t.isLt⟩ : Fin (n + 1)) = t := Fin.eta t t.isLt
        rw [heta]
        exact hwc
      have hle : spanPrefix b (t.val + 1) ≤ W :=
        prefix_le_of_coeff_ne_zero (b := b) (N := N) hN t.val t.isLt W hW w hwW hw_mem hcoeff
      refine ⟨t.val + 1, ?_, ?_⟩
      · omega
      · apply le_antisymm ?_ hle
        intro w' hw'W
        rw [mem_spanPrefix_iff]
        intro j hj
        by_contra hne
        have hjT : j ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, w', hw'W, hne⟩
        have hjle : j ≤ t := hTmax j hjT
        rw [Fin.le_def] at hjle
        omega

/-- 第 6 题：6-1、6-2、6-3、6-4 的合取。 -/
theorem p6 : p6_stmt.{u, v} := ⟨p6_1, p6_2, p6_3, p6_4⟩

end

end awesome_exams.ma111.midterm.y2022_spring.p6
