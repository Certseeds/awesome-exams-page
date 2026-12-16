module

public import awesome_exams.ma107.final.y2020_fall.p3.statement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option linter.style.header false

/-!
# 2020 秋 高等代数 I 期末 第 3 题：解答

依次证明：
- `p3_1`：子空间的交与（集合论）和仍是子空间；
- `p3_2`：由交空间的基分别扩充得到 `M₁`、`M₂` 的基后，合并向量组是 `M₁ + M₂` 的一组基；
- `p3_3`：有限维子空间的维数公式。
-/

namespace awesome_exams.ma107.final.y2020_fall.p3

public section

/-- 第 3-1 题：子空间的交与和仍是子空间。

交的封闭性直接由两个子空间各自的封闭性给出；集合论和 `setSum` 的封闭性则把
`x = s₁ + t₁`、`y = s₂ + t₂` 的见证相加（数乘同理），并用交换律/分配律对齐等式。 -/
theorem p3_1 : p3_1_stmt := by
  intro K V _ _ _ M1 M2
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨M1.zero_mem, M2.zero_mem⟩
    · rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
      exact ⟨M1.add_mem hx1 hy1, M2.add_mem hx2 hy2⟩
    · rintro a x ⟨hx1, hx2⟩
      exact ⟨M1.smul_mem a hx1, M2.smul_mem a hx2⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨0, M1.zero_mem, 0, M2.zero_mem, by simp⟩
    · rintro x ⟨s1, hs1, t1, ht1, rfl⟩ y ⟨s2, hs2, t2, ht2, rfl⟩
      exact ⟨s1 + s2, M1.add_mem hs1 hs2, t1 + t2, M2.add_mem ht1 ht2, by abel⟩
    · rintro a x ⟨s, hs, t, ht, rfl⟩
      exact ⟨a • s, M1.smul_mem a hs, a • t, M2.smul_mem a ht, by rw [smul_add]⟩

/-- 第 3-2 题：`{α, β, γ}` 是 `M₁ + M₂` 的一组基。

线性无关：将 `Fin r ⊕ (Fin s ⊕ Fin t)` 上的系数拆成 `c, d, f`，对应和向量
`A = ∑ c_i α_i`、`B = ∑ d_k β_k`、`C = ∑ f_l γ_l`，满足 `A + (B + C) = 0`。
由 `C = -(A + B)` 得 `C ∈ M₁`，又 `C ∈ M₂`，故 `C ∈ M₁ ⊓ M₂ = span α`；
写成 `C = ∑ a_i α_i` 后与 `C = ∑ f_l γ_l` 比较，用 `α, γ` 线性无关得 `C = 0` 且 `f = 0`；
于是 `A + B = 0`，用 `α, β` 线性无关得 `c = d = 0`。

张成：`M₁ + M₂ = M₁ ⊔ M₂`，对 `span (range (α ⊕ (β ⊕ γ)))` 与 `M₁ ⊔ M₂` 做双向包含，
只用 `span_le`、`span_mono`、`mem_span_of_mem` 与 `mem_sup_left/right`。 -/
theorem p3_2 : p3_2_stmt := by
  intro K V _ _ _ M1 M2 r s t α β γ _hα hαspan hαβ_ind hαβspan hαγ_ind hαγspan
  classical
  constructor
  · rw [Fintype.linearIndependent_iff] at hαβ_ind hαγ_ind ⊢
    intro g hg
    let A : V := ∑ i : Fin r, g (Sum.inl i) • α i
    let B : V := ∑ k : Fin s, g (Sum.inr (Sum.inl k)) • β k
    let C : V := ∑ l : Fin t, g (Sum.inr (Sum.inr l)) • γ l
    have hABC : A + (B + C) = 0 := by
      simpa [A, B, C, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hg
    have hA_mem : A ∈ M1 ⊓ M2 := by
      rw [← hαspan]
      rw [Submodule.mem_span_range_iff_exists_fun K]
      exact ⟨fun i => g (Sum.inl i), rfl⟩
    have hA_mem1 : A ∈ M1 := (Submodule.mem_inf.mp hA_mem).1
    have hB_mem1 : B ∈ M1 := by
      rw [← hαβspan]
      rw [Submodule.mem_span_range_iff_exists_fun K]
      refine ⟨Sum.elim (fun _ : Fin r => (0 : K)) (fun k : Fin s => g (Sum.inr (Sum.inl k))), ?_⟩
      simp [B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hC_mem2 : C ∈ M2 := by
      rw [← hαγspan]
      rw [Submodule.mem_span_range_iff_exists_fun K]
      refine ⟨Sum.elim (fun _ : Fin r => (0 : K)) (fun l : Fin t => g (Sum.inr (Sum.inr l))), ?_⟩
      simp [C, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hC_eq : C = -(A + B) :=
      eq_neg_of_add_eq_zero_right (by rw [add_assoc]; exact hABC)
    have hC_mem1 : C ∈ M1 := by
      rw [hC_eq]
      exact M1.neg_mem (M1.add_mem hA_mem1 hB_mem1)
    have hC_inf : C ∈ M1 ⊓ M2 := Submodule.mem_inf.mpr ⟨hC_mem1, hC_mem2⟩
    rw [← hαspan] at hC_inf
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hC_inf
    let gαγ : Fin r ⊕ Fin t → K := Sum.elim a (fun l => -g (Sum.inr (Sum.inr l)))
    have hsumαγ : ∑ i, gαγ i • (Sum.elim α γ) i = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [gαγ, Sum.elim_inl, Sum.elim_inr]
      rw [ha]
      simp [C, neg_smul, Finset.sum_neg_distrib]
    have hf : ∀ l, g (Sum.inr (Sum.inr l)) = 0 := fun l => by
      have := hαγ_ind gαγ hsumαγ (Sum.inr l)
      simpa [gαγ] using this
    have hC_zero : C = 0 := by
      simp [C, hf]
    have hAB : A + B = 0 := by
      simpa [hC_zero] using hABC
    let gαβ : Fin r ⊕ Fin s → K :=
      Sum.elim (fun i => g (Sum.inl i)) (fun k => g (Sum.inr (Sum.inl k)))
    have hsumαβ : ∑ i, gαβ i • (Sum.elim α β) i = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [gαβ, Sum.elim_inl, Sum.elim_inr]
      simpa [A, B] using hAB
    have hc : ∀ i, g (Sum.inl i) = 0 := fun i => by
      have := hαβ_ind gαβ hsumαβ (Sum.inl i)
      simpa [gαβ] using this
    have hd : ∀ k, g (Sum.inr (Sum.inl k)) = 0 := fun k => by
      have := hαβ_ind gαβ hsumαβ (Sum.inr k)
      simpa [gαβ] using this
    intro i
    cases i with
    | inl i => exact hc i
    | inr j =>
        cases j with
        | inl k => exact hd k
        | inr l => exact hf l
  · rw [Submodule.add_eq_sup]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      cases i with
      | inl a =>
          exact Submodule.mem_sup_left (by
            rw [← hαβspan]
            exact Submodule.mem_span_of_mem ⟨Sum.inl a, rfl⟩)
      | inr j =>
          cases j with
          | inl k =>
              exact Submodule.mem_sup_left (by
                rw [← hαβspan]
                exact Submodule.mem_span_of_mem ⟨Sum.inr k, rfl⟩)
          | inr l =>
              exact Submodule.mem_sup_right (by
                rw [← hαγspan]
                exact Submodule.mem_span_of_mem ⟨Sum.inr l, rfl⟩)
    · apply sup_le
      · rw [← hαβspan]
        apply Submodule.span_mono
        rintro x ⟨i, rfl⟩
        cases i with
        | inl a => exact ⟨Sum.inl a, rfl⟩
        | inr k => exact ⟨Sum.inr (Sum.inl k), rfl⟩
      · rw [← hαγspan]
        apply Submodule.span_mono
        rintro x ⟨i, rfl⟩
        cases i with
        | inl a => exact ⟨Sum.inl a, rfl⟩
        | inr l => exact ⟨Sum.inr (Sum.inr l), rfl⟩

/-- 第 3-3 题：维数公式。

用 `Submodule.add_eq_sup` 将 `M₁ + M₂` 换成 `M₁ ⊔ M₂`，再用
`Submodule.finrank_sup_add_finrank_inf_eq` 得到
`dim(M₁ ⊔ M₂) + dim(M₁ ⊓ M₂) = dim M₁ + dim M₂`，最后 `omega` 处理自然数减法。 -/
theorem p3_3 : p3_3_stmt := by
  intro K V _ _ _ M1 M2 h1 h2
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K := K) (V := V) M1 M2
  rw [Submodule.add_eq_sup]
  omega

end

end awesome_exams.ma107.final.y2020_fall.p3
