module

public import awesome_exams.ma107.final.y2020_fall.p8_1.statement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

set_option linter.style.header false

/-!
# 2020 秋 高等代数 I 期末 第 8-1 题：解答

设 `V = ℂ^n`（`n ≥ 1`），`S, T` 是 `V` 上的线性变换，`S * T = T * S`，`λ ∈ ℂ`。

- `p8_1_1`：`S` 与 `S - λ•1` 交换、`T` 与 `S - λ•1` 交换（后者用 `S * T = T * S`），
  故 `ker (S - λ•1)` 与 `range (S - λ•1)` 都是 `S`、`T` 的不变子空间。
- `p8_1_2`：由 `Module.End.exists_eigenvalue` 取 `S` 的特征值 `μ`，其特征子空间 `W` 非零且
  `T`-不变；再把 `T` 限制到 `W` 上取特征值 `ν`，即得公共特征向量。
- `p8_1_3`：对 `n` 归纳：取公共特征向量 `v`，令 `W = span {v}`，在商空间 `V ⧸ W` 上用归纳
  假设得同时上三角的基，再提升为 `V` 的基 `(v, …)`。
-/

namespace awesome_exams.ma107.final.y2020_fall.p8_1

open scoped Matrix

public section

private lemma exists_common_eigenvector {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (S T : Module.End ℂ V) (hST : S * T = T * S) :
    ∃ v : V, v ≠ 0 ∧ ∃ μ ν : ℂ, S v = μ • v ∧ T v = ν • v := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue S
  have hWne : S.eigenspace μ ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hμ
  have hTW : ∀ x ∈ S.eigenspace μ, T x ∈ S.eigenspace μ := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hSTx : S (T x) = T (S x) := by
      rw [← mul_apply_eq_comp, hST, mul_apply_eq_comp]
    rw [hSTx, hx, map_smul]
  have hN : Nontrivial (S.eigenspace μ) := Submodule.nontrivial_iff_ne_bot.mpr hWne
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (T.restrict hTW)
  obtain ⟨w, hw⟩ := hν.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff] at hw
  obtain ⟨hwW, hw0⟩ := hw
  refine ⟨w.1, ?_, μ, ν, ?_, ?_⟩
  · intro h
    exact hw0 (Subtype.ext h)
  · exact Module.End.mem_eigenspace_iff.mp w.2
  · have hW := (Module.End.mem_eigenspace_iff.mp hwW : (T.restrict hTW) w = ν • w)
    have := congrArg Subtype.val hW
    simpa using this

private lemma isUpperTriangular_of_repr {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin m) ℂ V) (f : Module.End ℂ V)
    (h : ∀ j : Fin m, ∃ c : Fin m → ℂ, (∀ i, j < i → c i = 0) ∧ f (b j) = ∑ i, c i • b i) :
    (LinearMap.toMatrix b b f).IsUpperTriangular := by
  intro i j hij
  rw [LinearMap.toMatrix_apply]
  obtain ⟨c, hc, hrep⟩ := h j
  rw [hrep]
  have hmap : b.repr (∑ k : Fin m, c k • b k) = ∑ k : Fin m, c k • Finsupp.single k (1 : ℂ) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, Module.Basis.repr_self]
  rw [hmap]
  have heval : (∑ k : Fin m, c k • Finsupp.single k (1 : ℂ)) i = c i := by
    simp [Finsupp.single_apply]
  rw [heval]
  exact hc i hij

/-- 第 8-1 (1) 题：`ker (S - λI)` 与 `range (S - λI)` 都是 `S`、`T` 的不变子空间。

`(S - λI)` 与 `S` 显然交换；又 `T` 与 `S` 交换，故 `T` 与 `(S - λI)` 交换。
`S`-不变性对任意 `S` 自动成立；`T`-不变性由交换性得到。 -/
theorem p8_1_1 : p8_1_1_stmt := by
  intro n _ S T lam hST
  have hS : (S - lam • 1) * S = S * (S - lam • 1) := by
    simp [mul_sub, sub_mul]
  have hT : (S - lam • 1) * T = T * (S - lam • 1) := by
    simp [mul_sub, sub_mul, hST]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← mul_apply_eq_comp, hS, mul_apply_eq_comp, hx, map_zero]
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← mul_apply_eq_comp, hT, mul_apply_eq_comp, hx, map_zero]
  · intro x hx
    rw [LinearMap.mem_range] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨S y, by rw [← mul_apply_eq_comp, hS, mul_apply_eq_comp]⟩
  · intro x hx
    rw [LinearMap.mem_range] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨T y, by rw [← mul_apply_eq_comp, hT, mul_apply_eq_comp]⟩

/-- 第 8-1 (2) 题：`S, T` 有公共的特征向量。

`S` 在 `ℂ^n` 上必有特征值 `μ`；其特征子空间 `W = eigenspace S μ` 非零，且对 `T` 不变。
把 `T` 限制到 `W` 上再用一次特征值存在性，得 `w ∈ W`（非零）与 `ν` 使 `T w = ν • w`，
而 `S w = μ • w`。 -/
theorem p8_1_2 : p8_1_2_stmt := by
  intro n _ S T hST
  exact exists_common_eigenvector S T hST


private theorem p8_1_3_aux : ∀ (m : ℕ), 1 ≤ m →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = m →
      ∀ (S T : Module.End ℂ V), S * T = T * S →
        ∃ b : Module.Basis (Fin m) ℂ V,
          (LinearMap.toMatrix b b S).IsUpperTriangular ∧
            (LinearMap.toMatrix b b T).IsUpperTriangular := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm V _ _ _ hfin S T hST
    rcases m with _ | k
    · omega
    · rcases k with _ | k
      · -- m = 1
        let b : Module.Basis (Fin 1) ℂ V := Module.finBasisOfFinrankEq ℂ V hfin
        refine ⟨b, ?_, ?_⟩ <;>
        · intro i j hij
          exfalso
          have hi := i.isLt
          have hj := j.isLt
          have h2 : (j : ℕ) < (i : ℕ) := hij
          omega
      · -- m = k + 2
        have hpos : 0 < Module.finrank ℂ V := by rw [hfin]; omega
        have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
        obtain ⟨v, hv0, μ, ν, hSv, hTv⟩ := exists_common_eigenvector S T hST
        have hWfin : Module.finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton hv0
        have hSW : ∀ x ∈ (ℂ ∙ v), S x ∈ (ℂ ∙ v) := by
          intro x hx
          rw [Submodule.mem_span_singleton] at hx
          obtain ⟨a, rfl⟩ := hx
          rw [map_smul, hSv, smul_smul, Submodule.mem_span_singleton]
          exact ⟨a * μ, rfl⟩
        have hTW : ∀ x ∈ (ℂ ∙ v), T x ∈ (ℂ ∙ v) := by
          intro x hx
          rw [Submodule.mem_span_singleton] at hx
          obtain ⟨a, rfl⟩ := hx
          rw [map_smul, hTv, smul_smul, Submodule.mem_span_singleton]
          exact ⟨a * ν, rfl⟩
        have hSW' : (ℂ ∙ v) ≤ Submodule.comap S (ℂ ∙ v) := by
          intro x hx
          rw [Submodule.mem_comap]
          exact hSW x hx
        have hTW' : (ℂ ∙ v) ≤ Submodule.comap T (ℂ ∙ v) := by
          intro x hx
          rw [Submodule.mem_comap]
          exact hTW x hx
        let Sq : Module.End ℂ (V ⧸ (ℂ ∙ v)) := (ℂ ∙ v).mapQ (ℂ ∙ v) S hSW'
        let Tq : Module.End ℂ (V ⧸ (ℂ ∙ v)) := (ℂ ∙ v).mapQ (ℂ ∙ v) T hTW'
        have hcomm : Sq * Tq = Tq * Sq := by
          apply LinearMap.ext
          intro q
          revert q
          intro q
          refine Submodule.Quotient.induction_on (p := (ℂ ∙ v)) q ?_
          intro x
          simp only [Sq, Tq, Submodule.mapQ_apply, mul_apply_eq_comp]
          rw [show S (T x) = T (S x) from by
            rw [← mul_apply_eq_comp, hST, mul_apply_eq_comp]]
        have hfinQ : Module.finrank ℂ (V ⧸ (ℂ ∙ v)) = k + 1 := by
          have h := Submodule.finrank_quotient_add_finrank (ℂ ∙ v)
          rw [hWfin, hfin] at h
          omega
        obtain ⟨b', hb'S, hb'T⟩ := ih (k + 1) (by omega) (by omega) (V ⧸ (ℂ ∙ v)) hfinQ Sq Tq hcomm
        have hxex : ∀ i : Fin (k+1), ∃ x : V, Submodule.Quotient.mk x = b' i :=
          fun i => Submodule.Quotient.mk_surjective (ℂ ∙ v) (b' i)
        choose x hx using hxex
        let bv : Fin (k+2) → V := Fin.cons v x
        have hxq : ∀ i : Fin (k+1), (ℂ ∙ v).mkQ (x i) = b' i := by
          intro i
          rw [Submodule.mkQ_apply]
          exact hx i
        have hvq : (ℂ ∙ v).mkQ v = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span (Set.mem_singleton v)
        have hli : LinearIndependent ℂ bv := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hg' : g 0 • v + ∑ i : Fin (k+1), g i.succ • x i = 0 := by
            rw [← hg, Fin.sum_univ_succ (f := fun i => g i • bv i)]
            simp [bv, Fin.cons_zero, Fin.cons_succ]
          have hmkQ : (ℂ ∙ v).mkQ (g 0 • v + ∑ i : Fin (k+1), g i.succ • x i) = 0 := by
            rw [hg', map_zero]
          rw [map_add, map_smul, hvq, smul_zero, zero_add, map_sum] at hmkQ
          simp only [map_smul, hxq] at hmkQ
          have hgs : ∀ i : Fin (k+1), g i.succ = 0 :=
            (Fintype.linearIndependent_iff.mp (b'.linearIndependent)) (fun i => g i.succ) hmkQ
          have hg0 : g 0 = 0 := by
            have h := hg'
            simp only [hgs, zero_smul, Finset.sum_const_zero, add_zero] at h
            exact (smul_eq_zero.mp h).resolve_right hv0
          intro i
          exact Fin.cases hg0 hgs i
        have hspan : ⊤ ≤ Submodule.span ℂ (Set.range bv) := by
          intro y _
          let c : Fin (k+1) → ℂ := fun i => b'.repr (Submodule.Quotient.mk y) i
          have hsum : (Submodule.Quotient.mk y : V ⧸ (ℂ ∙ v)) = ∑ i : Fin (k+1), c i • b' i :=
            (Module.Basis.sum_repr b' (Submodule.Quotient.mk y)).symm
          have hker : (ℂ ∙ v).mkQ (y - ∑ i : Fin (k+1), c i • x i) = 0 := by
            rw [map_sub, map_sum]
            simp only [map_smul, hxq]
            rw [Submodule.mkQ_apply, hsum, sub_self]
          have hmem : y - ∑ i : Fin (k+1), c i • x i ∈ (ℂ ∙ v) := by
            have h1 : y - ∑ i : Fin (k+1), c i • x i ∈ (ℂ ∙ v).mkQ.ker := by
              rw [LinearMap.mem_ker]
              exact hker
            rwa [Submodule.ker_mkQ] at h1
          obtain ⟨a, ha⟩ := (Submodule.mem_span_singleton).mp hmem
          have hy : y = a • v + ∑ i : Fin (k+1), c i • x i := by
            rw [ha, sub_add_cancel]
          rw [hy]
          apply Submodule.add_mem
          · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, by simp [bv, Fin.cons_zero]⟩)
          · refine Submodule.sum_mem _ (fun i _ => ?_)
            exact Submodule.smul_mem _ (c i)
              (Submodule.subset_span ⟨i.succ, by simp [bv, Fin.cons_succ]⟩)
        let b : Module.Basis (Fin (k+2)) ℂ V := Module.Basis.mk hli hspan
        have hb : ∀ i : Fin (k+2), b i = bv i := fun i => Module.Basis.mk_apply hli hspan i
        have hSrepr : ∀ j : Fin (k+2),
            ∃ c : Fin (k+2) → ℂ, (∀ i, j < i → c i = 0) ∧ S (b j) = ∑ i, c i • b i := by
          intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · refine ⟨fun i => if i = 0 then μ else 0, ?_, ?_⟩
            · intro i hi
              have : i ≠ 0 := by
                intro h
                rw [h] at hi
                exact lt_irrefl _ hi
              simp [this]
            · rw [Finset.sum_eq_single 0]
              · simp [hb 0, bv, Fin.cons_zero, hSv]
              · intro i _ hi
                simp [hi]
              · intro h
                exact absurd (Finset.mem_univ 0) h
          · let c' : Fin (k+1) → ℂ := fun i => b'.repr (Sq (b' j')) i
            have hc'mem : ∀ i, j' < i → c' i = 0 := by
              intro i hi
              have hto : c' i = (LinearMap.toMatrix b' b' Sq) i j' := by
                rw [LinearMap.toMatrix_apply]
              rw [hto]
              exact hb'S hi
            have hsum' : Sq (b' j') = ∑ i : Fin (k+1), c' i • b' i :=
              (Module.Basis.sum_repr b' (Sq (b' j'))).symm
            have hmkS : (ℂ ∙ v).mkQ (S (x j')) = Sq (b' j') := by
              rw [Submodule.mkQ_apply, ← hx j']
              show Submodule.Quotient.mk (S (x j')) = Sq (Submodule.Quotient.mk (x j'))
              rw [show Sq = (ℂ ∙ v).mapQ (ℂ ∙ v) S hSW' from rfl, Submodule.mapQ_apply]
            have hdiff : S (x j') - ∑ i : Fin (k+1), c' i • x i ∈ (ℂ ∙ v) := by
              have h1 : S (x j') - ∑ i : Fin (k+1), c' i • x i ∈ (ℂ ∙ v).mkQ.ker := by
                rw [LinearMap.mem_ker, map_sub, map_sum]
                simp only [map_smul, hxq]
                rw [hmkS, hsum', sub_self]
              rwa [Submodule.ker_mkQ] at h1
            obtain ⟨a, ha⟩ := (Submodule.mem_span_singleton).mp hdiff
            have hSx : S (x j') = a • v + ∑ i : Fin (k+1), c' i • x i := by
              rw [ha, sub_add_cancel]
            refine ⟨Fin.cases a c', ?_, ?_⟩
            · intro i hi
              revert hi
              refine Fin.cases ?_ (fun i' => ?_) i
              · intro hi
                exact absurd hi (by simp)
              · intro hi
                simp only [Fin.cases_succ]
                exact hc'mem i' (by
                  have h := hi
                  simp only [Fin.succ_lt_succ_iff] at h
                  exact h)
            · have hb0 : b 0 = v := by
                rw [hb 0]
                dsimp only [bv]
                rw [Fin.cons_zero]
              have hbs : ∀ i : Fin (k+1), b i.succ = x i := by
                intro i
                rw [hb i.succ]
                dsimp only [bv]
                rw [Fin.cons_succ]
              have hSb : S (b j'.succ) = S (x j') := by rw [hbs j']
              rw [hSb, hSx]
              conv_rhs => rw [Fin.sum_univ_succ]
              simp only [Fin.cases_zero, Fin.cases_succ, hb0, hbs]
        have hTrepr : ∀ j : Fin (k+2),
            ∃ c : Fin (k+2) → ℂ, (∀ i, j < i → c i = 0) ∧ T (b j) = ∑ i, c i • b i := by
          intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · refine ⟨fun i => if i = 0 then ν else 0, ?_, ?_⟩
            · intro i hi
              have : i ≠ 0 := by
                intro h
                rw [h] at hi
                exact lt_irrefl _ hi
              simp [this]
            · rw [Finset.sum_eq_single 0]
              · simp [hb 0, bv, Fin.cons_zero, hTv]
              · intro i _ hi
                simp [hi]
              · intro h
                exact absurd (Finset.mem_univ 0) h
          · let c' : Fin (k+1) → ℂ := fun i => b'.repr (Tq (b' j')) i
            have hc'mem : ∀ i, j' < i → c' i = 0 := by
              intro i hi
              have hto : c' i = (LinearMap.toMatrix b' b' Tq) i j' := by
                rw [LinearMap.toMatrix_apply]
              rw [hto]
              exact hb'T hi
            have hsum' : Tq (b' j') = ∑ i : Fin (k+1), c' i • b' i :=
              (Module.Basis.sum_repr b' (Tq (b' j'))).symm
            have hmkT : (ℂ ∙ v).mkQ (T (x j')) = Tq (b' j') := by
              rw [Submodule.mkQ_apply, ← hx j']
              show Submodule.Quotient.mk (T (x j')) = Tq (Submodule.Quotient.mk (x j'))
              rw [show Tq = (ℂ ∙ v).mapQ (ℂ ∙ v) T hTW' from rfl, Submodule.mapQ_apply]
            have hdiff : T (x j') - ∑ i : Fin (k+1), c' i • x i ∈ (ℂ ∙ v) := by
              have h1 : T (x j') - ∑ i : Fin (k+1), c' i • x i ∈ (ℂ ∙ v).mkQ.ker := by
                rw [LinearMap.mem_ker, map_sub, map_sum]
                simp only [map_smul, hxq]
                rw [hmkT, hsum', sub_self]
              rwa [Submodule.ker_mkQ] at h1
            obtain ⟨a, ha⟩ := (Submodule.mem_span_singleton).mp hdiff
            have hTx : T (x j') = a • v + ∑ i : Fin (k+1), c' i • x i := by
              rw [ha, sub_add_cancel]
            refine ⟨Fin.cases a c', ?_, ?_⟩
            · intro i hi
              revert hi
              refine Fin.cases ?_ (fun i' => ?_) i
              · intro hi
                exact absurd hi (by simp)
              · intro hi
                simp only [Fin.cases_succ]
                exact hc'mem i' (by
                  have h := hi
                  simp only [Fin.succ_lt_succ_iff] at h
                  exact h)
            · have hb0 : b 0 = v := by
                rw [hb 0]
                dsimp only [bv]
                rw [Fin.cons_zero]
              have hbs : ∀ i : Fin (k+1), b i.succ = x i := by
                intro i
                rw [hb i.succ]
                dsimp only [bv]
                rw [Fin.cons_succ]
              have hTb : T (b j'.succ) = T (x j') := by rw [hbs j']
              rw [hTb, hTx]
              conv_rhs => rw [Fin.sum_univ_succ]
              simp only [Fin.cases_zero, Fin.cases_succ, hb0, hbs]
        exact ⟨b, isUpperTriangular_of_repr b S hSrepr, isUpperTriangular_of_repr b T hTrepr⟩

theorem p8_1_3 : p8_1_3_stmt := by
  intro n _ S T hST
  have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
  have hn1 : 1 ≤ n := by
    have hn0 : n ≠ 0 := NeZero.out
    omega
  obtain ⟨b, hS, hT⟩ := p8_1_3_aux n hn1 (Fin n → ℂ) hfin S T hST
  exact ⟨b, hS, hT⟩

end

end awesome_exams.ma107.final.y2020_fall.p8_1
