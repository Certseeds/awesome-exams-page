module

public import awesome_exams.ma212.final.y2019_spring.p2_3.statement
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p2_3

open MeasureTheory

public section

private lemma pivot_cdf_strictMono {pivot : Measure ℝ}
    (hprob : IsProbabilityMeasure pivot)
    (hopen : Measure.IsOpenPosMeasure pivot) :
    StrictMono (fun a : ℝ => pivot.real (Set.Iic a)) := by
  haveI : IsProbabilityMeasure pivot := hprob
  haveI : Measure.IsOpenPosMeasure pivot := hopen
  intro a b hab
  have hIoo_pos : 0 < pivot.real (Set.Ioo a b) := by
    have h : 0 < pivot (Set.Ioo a b) := (Measure.measure_Ioo_pos pivot).mpr hab
    rw [measureReal_def]
    exact ENNReal.toReal_pos (ne_of_gt h) (measure_ne_top _ _)
  have hIoc_pos : 0 < pivot.real (Set.Ioc a b) := by
    have hsubset : Set.Ioo a b ⊆ Set.Ioc a b := Set.Ioo_subset_Ioc_self
    have hle := measureReal_mono (μ := pivot) hsubset
    linarith
  have hdiff_set : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · intro h
      exact ⟨not_le.mp h.2, h.1⟩
    · intro h
      exact ⟨h.2, not_le.mpr h.1⟩
  have hdiff := measureReal_sdiff (μ := pivot)
    (s₁ := Set.Iic b) (s₂ := Set.Iic a)
    (fun x hx => le_trans hx hab.le) measurableSet_Iic
  rw [hdiff_set] at hdiff
  linarith

private lemma pivot_real_Iic_neg {pivot : Measure ℝ}
    (hsymm : pivot.map (fun z : ℝ => -z) = pivot) (a : ℝ) :
    pivot.real (Set.Iic (-a)) = pivot.real (Set.Ici a) := by
  have hpre : (fun z : ℝ => -z) ⁻¹' Set.Ici a = Set.Iic (-a) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  calc
    pivot.real (Set.Iic (-a))
        = pivot.real ((fun z : ℝ => -z) ⁻¹' Set.Ici a) := by rw [hpre]
    _ = (pivot.map (fun z : ℝ => -z)).real (Set.Ici a) :=
        (MeasureTheory.map_measureReal_apply
          (by fun_prop : Measurable fun z : ℝ => -z) measurableSet_Ici).symm
    _ = pivot.real (Set.Ici a) := by rw [hsymm]

private lemma equalTail_symm_and_pos {pivot : Measure ℝ} {α qLow qHigh : ℝ}
    (hsym : IsSymmetricPivot pivot)
    (hα1 : α < 1)
    (hq : IsEqualTailQuantiles pivot α qLow qHigh) :
    qLow = -qHigh ∧ 0 < qHigh := by
  rcases hsym with ⟨hprob, hopen, hmap⟩
  rcases hq with ⟨hlow, hhigh⟩
  haveI : IsProbabilityMeasure pivot := hprob
  have hstrict := pivot_cdf_strictMono hprob hopen
  have hcdf_eq : pivot.real (Set.Iic qLow) = pivot.real (Set.Iic (-qHigh)) := by
    rw [pivot_real_Iic_neg hmap qHigh, hlow, hhigh]
  have hqeq : qLow = -qHigh := hstrict.injective hcdf_eq
  have hzero_symm : pivot.real (Set.Iic (0 : ℝ)) = pivot.real (Set.Ici (0 : ℝ)) := by
    simpa using pivot_real_Iic_neg hmap 0
  have huniv : (Set.Iic (0 : ℝ)) ∪ (Set.Ici (0 : ℝ)) = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total z 0
  have hle_sum : (1 : ℝ) ≤ pivot.real (Set.Iic (0 : ℝ)) + pivot.real (Set.Ici (0 : ℝ)) := by
    calc
      (1 : ℝ) = pivot.real Set.univ := probReal_univ.symm
      _ = pivot.real (Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ)) := by rw [huniv]
      _ ≤ pivot.real (Set.Iic (0 : ℝ)) + pivot.real (Set.Ici (0 : ℝ)) :=
          measureReal_union_le (Set.Iic (0 : ℝ)) (Set.Ici (0 : ℝ))
  have hhalf : (1 / 2 : ℝ) ≤ pivot.real (Set.Ici (0 : ℝ)) := by linarith
  have hqpos : 0 < qHigh := by
    by_contra hnot
    have hle : qHigh ≤ 0 := le_of_not_gt hnot
    have hsub : Set.Ici (0 : ℝ) ⊆ Set.Ici qHigh := fun z hz => le_trans hle hz
    have hmono := measureReal_mono (μ := pivot) hsub
    linarith
  exact ⟨hqeq, hqpos⟩

private lemma div_between_iff {x μ se qLow qHigh : ℝ} (hse : 0 < se) :
    (qLow ≤ (x - μ) / se ∧ (x - μ) / se ≤ qHigh) ↔
      (x - qHigh * se ≤ μ ∧ μ ≤ x - qLow * se) := by
  rw [le_div_iff₀ hse, div_le_iff₀ hse]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

theorem p2_3 : p2_3_stmt := by
  intro pivot se qLow qHigh L U h hL
  rcases h with ⟨hsym, _, hα1, hq, hse, hiff⟩
  rcases equalTail_symm_and_pos hsym hα1 hq with ⟨hqeq, hqpos⟩
  have hkey : ∀ μ : ℝ,
      (qLow ≤ (9 - μ) / se ∧ (9 - μ) / se ≤ qHigh) ↔
        (9 - qHigh * se ≤ μ ∧ μ ≤ 9 - qLow * se) :=
    fun μ => div_between_iff hse
  have hqle : qLow ≤ qHigh := by linarith
  have hnonempty : 9 - qHigh * se ≤ 9 - qLow * se := by
    have hmul : qLow * se ≤ qHigh * se := mul_le_mul_of_nonneg_right hqle hse.le
    linarith
  have hLle : L ≤ 9 - qHigh * se := by
    have hmem : qLow ≤ (9 - (9 - qHigh * se)) / se ∧
        (9 - (9 - qHigh * se)) / se ≤ qHigh :=
      (hkey (9 - qHigh * se)).mpr ⟨le_rfl, hnonempty⟩
    exact ((hiff (9 - qHigh * se)).mp hmem).1
  have hUge : 9 - qLow * se ≤ U := by
    have hmem : qLow ≤ (9 - (9 - qLow * se)) / se ∧
        (9 - (9 - qLow * se)) / se ≤ qHigh :=
      (hkey (9 - qLow * se)).mpr ⟨hnonempty, le_rfl⟩
    exact ((hiff (9 - qLow * se)).mp hmem).2
  have hLU : L ≤ U := by linarith
  have hLge : 9 - qHigh * se ≤ L := by
    have hmem := (hiff L).mpr ⟨le_rfl, hLU⟩
    exact ((hkey L).mp hmem).1
  have hUle : U ≤ 9 - qLow * se := by
    have hmem := (hiff U).mpr ⟨hLU, le_rfl⟩
    exact ((hkey U).mp hmem).2
  have hL_eq : L = 9 - qHigh * se := le_antisymm hLle hLge
  have hU_eq : U = 9 - qLow * se := le_antisymm hUle hUge
  rw [hqeq] at hU_eq
  linarith

end

end awesome_exams.ma212.final.y2019_spring.p2_3
