module

public import awesome_exams.ma212.final.y2020_spring.p2_5.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p2_5

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

private noncomputable def pw (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)

private lemma pw_hasSum (r : ℝ≥0) : HasSum (pw r) 1 := by
  unfold pw
  exact hasSum_one_poissonMeasure r

private lemma pw_shift_mean (r : ℝ≥0) (n : ℕ) :
    pw r (n + 1) * ((n + 1 : ℕ) : ℝ) = (r : ℝ) * pw r n := by
  simp only [pw]
  rw [Nat.factorial_succ]
  push_cast
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hn, hfac]
  ring

private lemma pw_hasSum_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ => pw r n * (n : ℝ)) (r : ℝ) := by
  have hw : HasSum (pw r) 1 := pw_hasSum r
  have hshift : HasSum (fun n : ℕ => pw r (n + 1) * ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
    have h : HasSum (fun n : ℕ => (r : ℝ) * pw r n) ((r : ℝ) * 1) := hw.mul_left (r : ℝ)
    convert h using 1
    · ext n; exact pw_shift_mean r n
    · ring
  have hfull : HasSum (fun n : ℕ => pw r n * (n : ℝ))
      ((r : ℝ) + ∑ i ∈ Finset.range 1, pw r i * (i : ℝ)) :=
    (hasSum_nat_add_iff 1).mp hshift
  have : ∑ i ∈ Finset.range 1, pw r i * (i : ℝ) = 0 := by simp
  rw [this, add_zero] at hfull
  exact hfull

private lemma pw_shift_sq (r : ℝ≥0) (n : ℕ) :
    pw r (n + 1) * (((n + 1 : ℕ) : ℝ) ^ 2) =
    (r : ℝ) * (pw r n * (n : ℝ)) + (r : ℝ) * pw r n := by
  have h := pw_shift_mean r n
  calc
    pw r (n + 1) * (((n + 1 : ℕ) : ℝ) ^ 2)
        = (pw r (n + 1) * ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) := by ring
    _ = ((r : ℝ) * pw r n) * ((n + 1 : ℕ) : ℝ) := by rw [h]
    _ = (r : ℝ) * (pw r n * (n : ℝ)) + (r : ℝ) * pw r n := by push_cast; ring

private lemma pw_hasSum_sq (r : ℝ≥0) :
    HasSum (fun n : ℕ => pw r n * ((n : ℝ) ^ 2)) ((r : ℝ) ^ 2 + (r : ℝ)) := by
  have hw : HasSum (pw r) 1 := pw_hasSum r
  have hf : HasSum (fun n : ℕ => pw r n * (n : ℝ)) (r : ℝ) := pw_hasSum_mean r
  have hshift : HasSum (fun n : ℕ => pw r (n + 1) * (((n + 1 : ℕ) : ℝ) ^ 2))
      ((r : ℝ) * (r : ℝ) + (r : ℝ) * 1) := by
    have h1 : HasSum (fun n : ℕ => (r : ℝ) * (pw r n * (n : ℝ))) ((r : ℝ) * (r : ℝ)) :=
      hf.mul_left (r : ℝ)
    have h2 : HasSum (fun n : ℕ => (r : ℝ) * pw r n) ((r : ℝ) * 1) := hw.mul_left (r : ℝ)
    convert h1.add h2 using 1
    · ext n; exact pw_shift_sq r n
  have hfull : HasSum (fun n : ℕ => pw r n * ((n : ℝ) ^ 2))
      (((r : ℝ) * (r : ℝ) + (r : ℝ) * 1) +
        ∑ i ∈ Finset.range 1, pw r i * ((i : ℝ) ^ 2)) :=
    (hasSum_nat_add_iff 1).mp hshift
  have : ∑ i ∈ Finset.range 1, pw r i * ((i : ℝ) ^ 2) = 0 := by simp
  rw [this, add_zero] at hfull
  simpa [sq] using hfull

private lemma integrable_id_poisson (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have hs : Summable (fun n : ℕ => pw r n * (n : ℝ)) := (pw_hasSum_mean r).summable
  convert hs using 1
  ext n
  rw [pw, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]

private lemma integrable_sq_poisson (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have hs : Summable (fun n : ℕ => pw r n * ((n : ℝ) ^ 2)) := (pw_hasSum_sq r).summable
  convert hs using 1
  ext n
  rw [pw, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]

private lemma memLp_id_poisson (r : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) := by
  rw [memLp_two_iff_integrable_sq]
  · exact integrable_sq_poisson r
  · fun_prop

private lemma integral_id_poisson (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = (r : ℝ) := by
  rw [integral_poissonMeasure]
  have h := (pw_hasSum_mean r).tsum_eq
  simpa [pw, smul_eq_mul] using h

private lemma integral_sq_poisson (r : ℝ≥0) :
    ∫ n : ℕ, ((n : ℝ) ^ 2) ∂poissonMeasure r = (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [integral_poissonMeasure]
  have h := (pw_hasSum_sq r).tsum_eq
  simpa [pw, smul_eq_mul] using h

private lemma variance_id_poisson (r : ℝ≥0) :
    variance (fun n : ℕ => (n : ℝ)) (poissonMeasure r) = (r : ℝ) := by
  have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) := memLp_id_poisson r
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [integral_id_poisson, integral_sq_poisson]
  ring

theorem p2_5 : p2_5_stmt := by
  change covariance (fun p : ℕ × ℕ => 2 * X25 p - Y25 p)
    (fun p : ℕ × ℕ => X25 p + Y25 p) poissonPair25 = 3
  have : IsProbabilityMeasure poissonPair25 := by
    unfold poissonPair25
    infer_instance
  let μ : Measure (ℕ × ℕ) := poissonPair25
  have hmemX : MemLp (fun p : ℕ × ℕ => X25 p) 2 μ := by
    have hbase : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure (3 : ℝ≥0)) :=
      memLp_id_poisson 3
    have h := hbase.comp_fst (poissonMeasure (3 : ℝ≥0))
    simpa [μ, poissonPair25, X25, Function.comp_def] using h
  have hmemY : MemLp (fun p : ℕ × ℕ => Y25 p) 2 μ := by
    have hbase : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure (3 : ℝ≥0)) :=
      memLp_id_poisson 3
    have h := hbase.comp_snd (poissonMeasure (3 : ℝ≥0))
    simpa [μ, poissonPair25, Y25, Function.comp_def] using h
  have h2X : MemLp (fun p : ℕ × ℕ => 2 * X25 p) 2 μ := hmemX.const_mul 2
  have hXY : MemLp (fun p : ℕ × ℕ => X25 p + Y25 p) 2 μ := hmemX.add hmemY
  have hcovXY : covariance X25 Y25 μ = 0 := by
    change covariance (fun p : ℕ × ℕ => ((p.1 : ℕ) : ℝ))
      (fun p : ℕ × ℕ => ((p.2 : ℕ) : ℝ)) μ = 0
    have h := covariance_fst_snd_prod (μ := poissonMeasure (3 : ℝ≥0))
      (ν := poissonMeasure (3 : ℝ≥0))
      (X := fun n : ℕ => (n : ℝ)) (Y := fun n : ℕ => (n : ℝ))
      (memLp_id_poisson 3) (memLp_id_poisson 3)
    simpa [μ, poissonPair25] using h
  have hvarX : variance X25 μ = 3 := by
    have hmp : MeasurePreserving Prod.fst μ (poissonMeasure (3 : ℝ≥0)) := measurePreserving_fst
    have hXae : AEMeasurable (fun n : ℕ => (n : ℝ)) (μ.map Prod.fst) := by
      rw [hmp.map_eq]
      fun_prop
    have hYae : AEMeasurable (Prod.fst : (ℕ × ℕ) → ℕ) μ := measurable_fst.aemeasurable
    have hvm := variance_map (μ := μ) (Y := (Prod.fst : (ℕ × ℕ) → ℕ))
      (X := fun n : ℕ => (n : ℝ)) hXae hYae
    rw [hmp.map_eq] at hvm
    have hXfun : X25 = (fun n : ℕ => (n : ℝ)) ∘ (Prod.fst : (ℕ × ℕ) → ℕ) := by
      funext p; rfl
    rw [hXfun, ← hvm]
    exact variance_id_poisson 3
  have hvarY : variance Y25 μ = 3 := by
    have hmp : MeasurePreserving Prod.snd μ (poissonMeasure (3 : ℝ≥0)) := measurePreserving_snd
    have hXae : AEMeasurable (fun n : ℕ => (n : ℝ)) (μ.map Prod.snd) := by
      rw [hmp.map_eq]
      fun_prop
    have hYae : AEMeasurable (Prod.snd : (ℕ × ℕ) → ℕ) μ := measurable_snd.aemeasurable
    have hvm := variance_map (μ := μ) (Y := (Prod.snd : (ℕ × ℕ) → ℕ))
      (X := fun n : ℕ => (n : ℝ)) hXae hYae
    rw [hmp.map_eq] at hvm
    have hYfun : Y25 = (fun n : ℕ => (n : ℝ)) ∘ (Prod.snd : (ℕ × ℕ) → ℕ) := by
      funext p; rfl
    rw [hYfun, ← hvm]
    exact variance_id_poisson 3
  change covariance ((fun p : ℕ × ℕ => 2 * X25 p) - (fun p : ℕ × ℕ => Y25 p))
    (fun p : ℕ × ℕ => X25 p + Y25 p) μ = 3
  rw [covariance_sub_left h2X hmemY hXY]
  change covariance (fun p : ℕ × ℕ => 2 * X25 p)
      ((fun p : ℕ × ℕ => X25 p) + (fun p : ℕ × ℕ => Y25 p)) μ -
    covariance (fun p : ℕ × ℕ => Y25 p)
      ((fun p : ℕ × ℕ => X25 p) + (fun p : ℕ × ℕ => Y25 p)) μ = 3
  rw [covariance_add_right h2X hmemX hmemY]
  rw [covariance_add_right hmemY hmemX hmemY]
  rw [covariance_const_mul_left (X := X25) (Y := X25) (μ := μ) 2]
  rw [covariance_const_mul_left (X := X25) (Y := Y25) (μ := μ) 2]
  rw [covariance_comm (Y := X25) (X := Y25) (μ := μ)]
  rw [hcovXY]
  rw [covariance_self hmemX.aemeasurable, covariance_self hmemY.aemeasurable]
  rw [hvarX, hvarY]
  norm_num

end

end awesome_exams.ma212.final.y2020_spring.p2_5
