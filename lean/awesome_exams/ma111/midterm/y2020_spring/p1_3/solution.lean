module

public import awesome_exams.ma111.midterm.y2020_spring.p1_3.statement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_3

public section

/-- 若 `m` 是使 `N ^ m = 0` 的最小正整数，则 `N ^ (m - 1) v ≠ 0`（其中 `v` 是循环向量）。
否则 `N ^ (m - 1)` 消去整个轨道，从而消去 `V`，与 `m` 的最小性或 `finrank V = 6` 矛盾。 -/
private lemma pow_pred_apply_ne_zero
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    {N : Module.End K V} {v : V} {m : ℕ}
    (hm_pos : 0 < m)
    (hm_min : ∀ k : ℕ, 0 < k → N ^ k = 0 → m ≤ k)
    (hv : Submodule.span K (Set.range (fun i : ℕ => (N ^ i) v)) = ⊤)
    (hdim : Module.finrank K V = 6) :
    (N ^ (m - 1)) v ≠ 0 := by
  intro hzero
  -- `N ^ (m - 1)` 消去轨道上的每个向量
  have hsub : Set.range (fun i : ℕ => (N ^ i) v) ⊆ LinearMap.ker (N ^ (m - 1)) := by
    rintro _ ⟨i, rfl⟩
    change (N ^ (m - 1)) ((N ^ i) v) = 0
    calc
      (N ^ (m - 1)) ((N ^ i) v) = (N ^ (m - 1) * N ^ i) v := by rw [mul_apply_eq_comp]
      _ = (N ^ (m - 1 + i)) v := by rw [pow_add]
      _ = (N ^ (i + (m - 1))) v := by rw [Nat.add_comm]
      _ = (N ^ i * N ^ (m - 1)) v := by rw [pow_add]
      _ = (N ^ i) ((N ^ (m - 1)) v) := by rw [mul_apply_eq_comp]
      _ = 0 := by rw [hzero, map_zero]
  -- 轨道张成整个 `V`，故 `N ^ (m - 1)` 消去整个 `V`
  have hker : Submodule.span K (Set.range (fun i : ℕ => (N ^ i) v)) ≤
      LinearMap.ker (N ^ (m - 1)) := Submodule.span_le.mpr hsub
  rw [hv] at hker
  have htop : LinearMap.ker (N ^ (m - 1)) = ⊤ := le_antisymm le_top hker
  have hN0 : N ^ (m - 1) = 0 := by
    rw [← LinearMap.ker_eq_top]
    exact htop
  by_cases hm1 : m = 1
  · -- `m = 1` 时 `N = 0`，循环向量只能张成一维空间，与 `finrank V = 6` 矛盾
    have hv0 : v = 0 := by
      have h : (N ^ 0) v = 0 := by simpa [hm1] using hzero
      simpa using h
    have horbit : Set.range (fun i : ℕ => (N ^ i) v) = {0} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        simp [hv0]
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨0, by simp [hv0]⟩
    have htop_bot : (⊤ : Submodule K V) = ⊥ := by
      rw [← hv, horbit]
      simp
    have hV0 : Module.finrank K V = 0 := by
      have h := congrArg (fun s : Submodule K V => Module.finrank K s) htop_bot
      rw [finrank_top, finrank_bot] at h
      exact h
    omega
  · have hpos : 0 < m - 1 := by omega
    exact absurd (hm_min (m - 1) hpos hN0) (by omega)

/-- 若 `m` 是使 `N ^ m = 0` 的最小正整数且 `N ^ (m - 1) v ≠ 0`，则
`{v, N v, ..., N ^ (m - 1) v}` 线性无关。 -/
private lemma linearIndependent_pow_apply
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {N : Module.End K V} {v : V} {m : ℕ}
    (hmv : (N ^ m) v = 0)
    (hpow_ne : (N ^ (m - 1)) v ≠ 0) :
    LinearIndependent K (fun i : Fin m => (N ^ (i : ℕ)) v) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hgoal
  obtain ⟨i₀, hi₀⟩ := not_forall.mp hgoal
  -- 取最小的非零系数下标
  let p : ℕ → Prop := fun i => ∃ hi : i < m, g ⟨i, hi⟩ ≠ 0
  have hex : ∃ i, p i := ⟨i₀, i₀.isLt, hi₀⟩
  let j : ℕ := Nat.find hex
  have hj_spec : p j := Nat.find_spec hex
  obtain ⟨hj_lt, hj_ne⟩ := hj_spec
  let jf : Fin m := ⟨j, hj_lt⟩
  have hjf_val : (jf : ℕ) = j := rfl
  have hjf_ne : g jf ≠ 0 := hj_ne
  have hmin : ∀ i : Fin m, i < jf → g i = 0 := by
    intro i hij
    by_contra hine
    have hp : p (i : ℕ) := ⟨i.isLt, hine⟩
    have hilt : (i : ℕ) < j := by
      have : (i : ℕ) < (jf : ℕ) := hij
      omega
    exact Nat.find_min hex hilt hp
  -- 对线性关系作用 `N ^ (m - 1 - j)`
  have h1 : (N ^ (m - 1 - j)) (∑ i : Fin m, g i • (N ^ (i : ℕ)) v) = 0 := by
    rw [hg, map_zero]
  have h2 : ∑ i : Fin m, g i • (N ^ (m - 1 - j + (i : ℕ))) v = 0 := by
    calc
      ∑ i : Fin m, g i • (N ^ (m - 1 - j + (i : ℕ))) v
          = (N ^ (m - 1 - j)) (∑ i : Fin m, g i • (N ^ (i : ℕ)) v) := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [map_smul]
            congr 1
            rw [← mul_apply_eq_comp, ← pow_add]
      _ = 0 := h1
  -- 除 `i = j` 外各项均为零：`i < j` 时系数为零，`i > j` 时幂次已达 `m`
  have hsum : ∑ i : Fin m, g i • (N ^ (m - 1 - j + (i : ℕ))) v =
      g jf • (N ^ (m - 1)) v := by
    rw [Finset.sum_eq_single_of_mem jf (Finset.mem_univ jf)]
    · congr 1
      have hej : m - 1 - j + (jf : ℕ) = m - 1 := by omega
      rw [hej]
    · intro i _ hij
      by_cases hlt : i < jf
      · rw [hmin i hlt, zero_smul]
      · have hji : jf < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
        have hge : m ≤ m - 1 - j + (i : ℕ) := by
          have hji' : (jf : ℕ) < (i : ℕ) := hji
          omega
        have hzero : (N ^ (m - 1 - j + (i : ℕ))) v = 0 :=
          Module.End.pow_map_zero_of_le hge hmv
        rw [hzero, smul_zero]
  have h3 : g jf • (N ^ (m - 1)) v = 0 := hsum.symm.trans h2
  -- 由 `N ^ (m - 1) v ≠ 0` 得 `g j = 0`，矛盾
  have hgj : g jf = 0 := by
    by_contra hne
    apply hpow_ne
    have h := congrArg (fun x : V => (g jf)⁻¹ • x) h3
    rw [smul_zero, smul_smul] at h
    rw [inv_mul_cancel₀ hne, one_smul] at h
    exact h
  exact hjf_ne hgj

theorem p1_3 : p1_3_stmt := by
  intro K _ V _ _ _ hdim N hN
  classical
  rw [IsCyclicNilpotent] at hN
  obtain ⟨hnil, hcyc⟩ := hN
  rw [HasCyclicVector] at hcyc
  obtain ⟨v, hv⟩ := hcyc
  rw [IsNilpotentEnd] at hnil
  -- `m`：使 `N ^ m = 0` 的最小正整数
  let m := Nat.find hnil
  have hm_pos : 0 < m := (Nat.find_spec hnil).1
  have hm_zero : N ^ m = 0 := (Nat.find_spec hnil).2
  have hm_min : ∀ k : ℕ, 0 < k → N ^ k = 0 → m ≤ k := by
    intro k hk hk0
    exact Nat.find_min' hnil ⟨hk, hk0⟩
  have hpow_ne : (N ^ (m - 1)) v ≠ 0 :=
    pow_pred_apply_ne_zero hm_pos hm_min hv hdim
  have hmv : (N ^ m) v = 0 := by rw [hm_zero]; rfl
  have hli_m : LinearIndependent K (fun i : Fin m => (N ^ (i : ℕ)) v) :=
    linearIndependent_pow_apply hmv hpow_ne
  -- `{N ^ i v | i < m}` 张成整个 `V`
  have hrange_sub : Set.range (fun i : ℕ => (N ^ i) v) ⊆
      Submodule.span K (Set.range (fun i : Fin m => (N ^ (i : ℕ)) v)) := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : i < m
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · have hge : m ≤ i := le_of_not_gt hi
      have hzero : (N ^ i) v = 0 := Module.End.pow_map_zero_of_le hge hmv
      simp only [hzero]
      exact Submodule.zero_mem _
  have hspan_m : Submodule.span K (Set.range (fun i : Fin m => (N ^ (i : ℕ)) v)) = ⊤ := by
    have hle : Submodule.span K (Set.range (fun i : ℕ => (N ^ i) v)) ≤
        Submodule.span K (Set.range (fun i : Fin m => (N ^ (i : ℕ)) v)) :=
      Submodule.span_le.mpr hrange_sub
    rw [hv] at hle
    exact le_antisymm le_top hle
  -- 线性无关且张成，故 `m = finrank V = 6`
  have hfin : Module.finrank K V = m := by
    rw [← finrank_top, ← hspan_m, finrank_span_eq_card hli_m, Fintype.card_fin]
  have hm_eq : m = 6 := hfin.symm.trans hdim
  rw [hm_eq] at hli_m
  have hli6 : LinearIndependent K (fun i : Fin 6 => (N ^ (i : ℕ)) v) := hli_m
  have hN6 : N ^ 6 = 0 := by
    rw [hm_eq] at hm_zero
    exact hm_zero
  -- 以 `b i = N ^ i v`（`i : Fin 6`）为基
  let b : Module.Basis (Fin 6) K V :=
    basisOfLinearIndependentOfCardEqFinrank (K := K) (V := V) hli6
      (by rw [Fintype.card_fin]; exact hdim.symm)
  have hb : ∀ i : Fin 6, b i = (N ^ (i : ℕ)) v := by
    intro i
    simp [b]
  -- `b 5 = N ^ 5 v ∈ ker N`
  have hb5_mem : b 5 ∈ LinearMap.ker N := by
    simp only [LinearMap.mem_ker]
    rw [hb 5, ← mul_apply_eq_comp, ← pow_succ']
    have h5 : ((5 : Fin 6) : ℕ) + 1 = 6 := by norm_num
    rw [h5, hN6]
    rfl
  have hspan_b5_le : Submodule.span K {b 5} ≤ LinearMap.ker N := by
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hb5_mem
  -- 反方向：`x ∈ ker N` 的基展开系数 `c` 满足 `c 0 = ... = c 4 = 0`
  have hker_le : LinearMap.ker N ≤ Submodule.span K {b 5} := by
    intro x hx
    simp only [LinearMap.mem_ker] at hx
    let c : Fin 6 → K := fun i => b.repr x i
    have hxsum : ∑ i : Fin 6, c i • b i = x := b.sum_repr x
    have hrel : ∑ i : Fin 6, c i • N (b i) = 0 := by
      calc
        ∑ i : Fin 6, c i • N (b i) = N (∑ i : Fin 6, c i • b i) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul]
        _ = N x := by rw [hxsum]
        _ = 0 := hx
    have hN0 : N (b 0) = b 1 := by
      rw [hb 0, hb 1, ← mul_apply_eq_comp, ← pow_succ']
      norm_num
    have hN1 : N (b 1) = b 2 := by
      rw [hb 1, hb 2, ← mul_apply_eq_comp, ← pow_succ']
      norm_num
    have hN2 : N (b 2) = b 3 := by
      rw [hb 2, hb 3, ← mul_apply_eq_comp, ← pow_succ']
      norm_num
    have hN3 : N (b 3) = b 4 := by
      rw [hb 3, hb 4, ← mul_apply_eq_comp, ← pow_succ']
      norm_num
    have hN4 : N (b 4) = b 5 := by
      rw [hb 4, hb 5, ← mul_apply_eq_comp, ← pow_succ']
      norm_num
    have hN5 : N (b 5) = 0 := by
      rw [hb 5, ← mul_apply_eq_comp, ← pow_succ']
      have h5 : ((5 : Fin 6) : ℕ) + 1 = 6 := by norm_num
      rw [h5, hN6]
      rfl
    have hrel' : c 0 • b 1 + c 1 • b 2 + c 2 • b 3 + c 3 • b 4 + c 4 • b 5 = 0 := by
      have h := hrel
      rw [Fin.sum_univ_six] at h
      simp only [hN0, hN1, hN2, hN3, hN4, hN5, smul_zero, add_zero] at h
      exact h
    -- 把 `b 1, ..., b 5` 上的关系补成 `b 0, ..., b 5` 上的关系，再用 `b` 的线性无关性
    let g : Fin 6 → K := fun i => if (i : ℕ) = 0 then 0 else c ⟨(i : ℕ) - 1, by omega⟩
    have g0 : g 0 = 0 := by simp [g]
    have g1 : g 1 = c 0 := by simp [g]
    have g2 : g 2 = c 1 := by simp [g]
    have g3 : g 3 = c 2 := by simp [g]
    have g4 : g 4 = c 3 := by simp [g]
    have g5 : g 5 = c 4 := by simp [g]
    have hgrel : ∑ i : Fin 6, g i • b i = 0 := by
      rw [Fin.sum_univ_six]
      simp only [g0, g1, g2, g3, g4, g5, zero_smul, zero_add]
      exact hrel'
    have hg := (Fintype.linearIndependent_iff.mp (Module.Basis.linearIndependent b)) g hgrel
    have hc0 : c 0 = 0 := by have := hg 1; rwa [g1] at this
    have hc1 : c 1 = 0 := by have := hg 2; rwa [g2] at this
    have hc2 : c 2 = 0 := by have := hg 3; rwa [g3] at this
    have hc3 : c 3 = 0 := by have := hg 4; rwa [g4] at this
    have hc4 : c 4 = 0 := by have := hg 5; rwa [g5] at this
    have hx5 : x = c 5 • b 5 := by
      rw [← hxsum, Fin.sum_univ_six]
      simp only [hc0, hc1, hc2, hc3, hc4, zero_smul, zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨c 5, hx5.symm⟩
  -- 故 `ker N = span {N ^ 5 v}`，而 `N ^ 5 v ≠ 0`，故其维数为 1
  have hker_eq : LinearMap.ker N = Submodule.span K {b 5} := le_antisymm hker_le hspan_b5_le
  rw [hker_eq]
  exact finrank_span_singleton (Module.Basis.ne_zero b 5)

end

end awesome_exams.ma111.midterm.y2020_spring.p1_3
