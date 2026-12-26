module

public import awesome_exams.ma103.midterm.y2023_fall.p1_4.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p1_4

@[expose] public section

theorem p1_4 : p1_4_stmt := by
  intro d k hk A hA
  have hfin : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range A.col)) = 1 := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact hA
  obtain ⟨u0, _hu0_ne, hu_span⟩ := finrank_eq_one_iff'.mp hfin
  let u : Fin d → ℝ := (u0 : Fin d → ℝ)
  have hcols : ∀ j : Fin d, ∃ v : ℝ, v • u = A.col j := by
    intro j
    have hmem : A.col j ∈ Submodule.span ℝ (Set.range A.col) :=
      Submodule.subset_span (Set.mem_range_self j)
    obtain ⟨c, hc⟩ := hu_span ⟨A.col j, hmem⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose v hv using hcols
  have hA_eq : A = Matrix.vecMulVec u v := by
    ext i j
    have h := congrFun (hv j) i
    simpa [Matrix.vecMulVec, Matrix.col, Pi.smul_apply, smul_eq_mul, mul_comm] using h.symm
  set s : ℝ := ∑ x, v x * u x with hs
  have hAA : A * A = s • A := by
    ext i j
    rw [hA_eq]
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hs]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  match k with
  | 0 => omega
  | n + 1 =>
    clear hk
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * s, ?_⟩
      rw [pow_succ, hc, Matrix.smul_mul, hAA, smul_smul]

end

end awesome_exams.ma103.midterm.y2023_fall.p1_4
