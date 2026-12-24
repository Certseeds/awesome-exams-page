module

public import awesome_exams.ma212.final.y2022_spring.p1_4.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p1_4

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

public section

private lemma variance_estimator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : ℝ) (s : ℝ≥0) (w : Fin 3 → ℝ)
    (X : Fin 3 → Ω → ℝ)
    (hX : ∀ i : Fin 3, HasLaw (X i) (gaussianReal μ s) P)
    (hind : iIndepFun X P) :
    Var[estimator w X; P] = (∑ i : Fin 3, w i ^ 2) * (s : ℝ) := by
  let Y : Fin 3 → Ω → ℝ := fun i ω => w i * X i ω
  have hmemX : ∀ i : Fin 3, MemLp (X i) 2 P := fun i =>
    (hX i).memLp (memLp_id_gaussianReal (2 : ℝ≥0))
  have hmemY : ∀ i : Fin 3, MemLp (Y i) 2 P := fun i => (hmemX i).const_mul (w i)
  have hpair : Set.Pairwise ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun i j => Y i ⟂ᵢ[P] Y j) := by
    intro i _ j _ hij
    have h := hind.indepFun hij
    have hcomp := h.comp (φ := fun x : ℝ => w i * x) (ψ := fun x : ℝ => w j * x)
      (by fun_prop) (by fun_prop)
    simpa [Y, Function.comp_def] using hcomp
  have hvarsum := IndepFun.variance_sum (μ := P) (s := Finset.univ) (X := Y)
    (fun i _ => hmemY i) hpair
  have hest : estimator w X = ∑ i ∈ Finset.univ, Y i := by
    ext ω
    simp [estimator, Y, Finset.sum_apply]
  calc Var[estimator w X; P]
      = Var[∑ i ∈ Finset.univ, Y i; P] := by rw [hest]
    _ = ∑ i ∈ Finset.univ, Var[Y i; P] := hvarsum
    _ = ∑ i ∈ Finset.univ, w i ^ 2 * (s : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Y, variance_const_mul, (hX i).variance_eq]
    _ = (∑ i ∈ Finset.univ, w i ^ 2) * (s : ℝ) := by rw [Finset.sum_mul]

private lemma sum_sq_weight1 : (∑ i : Fin 3, weight1 i ^ 2) = 7 / 18 := by
  simp [Fin.sum_univ_three, weight1]
  norm_num

private lemma sum_sq_weight2 : (∑ i : Fin 3, weight2 i ^ 2) = 3 / 8 := by
  simp [Fin.sum_univ_three, weight2]
  norm_num

private lemma sum_sq_weight3 : (∑ i : Fin 3, weight3 i ^ 2) = 1 / 3 := by
  simp [Fin.sum_univ_three, weight3]
  norm_num

private lemma sum_sq_weight4 : (∑ i : Fin 3, weight4 i ^ 2) = 9 / 25 := by
  simp [Fin.sum_univ_three, weight4]
  norm_num

theorem p1_4 : p1_4_stmt := by
  intro Ω _ P _ μ s X hX hind hs
  have v1 := variance_estimator P μ s weight1 X hX hind
  have v2 := variance_estimator P μ s weight2 X hX hind
  have v3 := variance_estimator P μ s weight3 X hX hind
  have v4 := variance_estimator P μ s weight4 X hX hind
  rw [v1, sum_sq_weight1, v2, sum_sq_weight2, v3, sum_sq_weight3, v4, sum_sq_weight4]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> nlinarith

end

end awesome_exams.ma212.final.y2022_spring.p1_4
