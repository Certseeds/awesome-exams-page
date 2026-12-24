module

public import awesome_exams.ma212.final.y2021_fall.p3_4.statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2021_fall.p3_4

open MeasureTheory ProbabilityTheory

public section

private lemma paretoDensity_nonneg {θ : ℝ} (hθ : 1 < θ) (x : ℝ) :
    0 ≤ paretoDensity θ x := by
  unfold paretoDensity
  split_ifs with h
  · have hθpos : 0 < θ := by linarith
    have hxpos : 0 < x := by linarith
    positivity
  · rfl

private lemma measurable_paretoDensity {θ : ℝ} (hθ : 1 < θ) :
    Measurable (paretoDensity θ) := by
  have hf : ContinuousOn (fun x : ℝ => θ / x ^ (θ + 1)) (Set.Ioi 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (Real.continuous_rpow_const (q := θ + 1) (by linarith)).continuousOn
    · intro x hx
      exact (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp hx]) (θ + 1)).ne'
  have hg : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi 1)ᶜ := continuousOn_const
  have h := ContinuousOn.measurable_piecewise (s := Set.Ioi (1 : ℝ)) hf hg measurableSet_Ioi
  have heq : paretoDensity θ = (Set.Ioi (1 : ℝ)).piecewise
      (fun x : ℝ => θ / x ^ (θ + 1)) (fun _ : ℝ => 0) := by
    funext x
    unfold paretoDensity
    by_cases hx : 1 < x
    · rw [Set.piecewise_eq_of_mem (s := Set.Ioi (1 : ℝ)) _ _ (Set.mem_Ioi.mpr hx)]
      simp [hx]
    · rw [Set.piecewise_eq_of_notMem (s := Set.Ioi (1 : ℝ)) _ _ (by simpa [Set.mem_Ioi] using hx)]
      simp [hx]
  rw [heq]
  exact h

private lemma popMean_formula {θ : ℝ} (hθ : 1 < θ) :
    popMean θ = θ / (θ - 1) := by
  unfold popMean paretoMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun x : ℝ => ENNReal.ofReal (paretoDensity θ x))
    (measurable_paretoDensity hθ).ennreal_ofReal
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  have hnonneg := paretoDensity_nonneg hθ
  have hcongr : (fun x : ℝ => (ENNReal.ofReal (paretoDensity θ x)).toReal • x) =
      fun x : ℝ => x * paretoDensity θ x := by
    funext x
    rw [ENNReal.toReal_ofReal (hnonneg x), smul_eq_mul, mul_comm]
  rw [hcongr]
  have hsupport : ∫ x : ℝ, x * paretoDensity θ x =
      ∫ x in Set.Ioi (1 : ℝ), θ * x ^ (-θ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (1 : ℝ))
      (f := fun x : ℝ => x * paretoDensity θ x)]
    · refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      unfold paretoDensity
      simp only [hx1, if_true]
      have hpow : x ^ (θ + 1) = x ^ θ * x := by
        have := Real.rpow_add hxpos θ 1
        simpa [Real.rpow_one] using this
      have hpowne : x ^ θ ≠ 0 := (Real.rpow_pos_of_pos hxpos θ).ne'
      rw [hpow, Real.rpow_neg hxpos.le]
      field_simp [hxpos.ne', hpowne]
    · intro x hx
      have hnot : ¬ 1 < x := by
        intro h; exact hx (Set.mem_Ioi.mpr h)
      unfold paretoDensity
      simp [hnot]
  rw [hsupport]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt
    (a := -θ) (by linarith) (c := 1) zero_lt_one]
  have hne : -θ + 1 ≠ 0 := by linarith
  have hden : θ - 1 ≠ 0 := by linarith
  rw [Real.one_rpow]
  field_simp [hne, hden]
  ring

private lemma paretoDensity_gt {θ x : ℝ} (hx : 1 < x) :
    paretoDensity θ x = θ / x ^ (θ + 1) := by
  unfold paretoDensity
  simp [hx]

private lemma logLik_formula {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i : Fin n, 1 < x i)
    (θ : ℝ) (hθ : 1 < θ) :
    logLik x θ = (n : ℝ) * Real.log θ - (θ + 1) * ∑ i : Fin n, Real.log (x i) := by
  unfold logLik
  have hterm : ∀ i : Fin n, Real.log (paretoDensity θ (x i)) =
      Real.log θ - (θ + 1) * Real.log (x i) := by
    intro i
    rw [paretoDensity_gt (θ := θ) (hx i)]
    have hxpos : 0 < x i := by linarith [hx i]
    have hθpos : 0 < θ := by linarith
    have hpowpos : 0 < (x i) ^ (θ + 1) := Real.rpow_pos_of_pos hxpos _
    rw [Real.log_div hθpos.ne' hpowpos.ne', Real.log_rpow hxpos]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have hsumlog : (∑ i : Fin n, Real.log θ) = (n : ℝ) * Real.log θ := by
    rw [Finset.sum_const]
    simp [Finset.card_univ, smul_eq_mul]
  have hsummul : (∑ i : Fin n, (θ + 1) * Real.log (x i)) =
      (θ + 1) * ∑ i : Fin n, Real.log (x i) := by
    rw [Finset.mul_sum]
  rw [hsumlog, hsummul]

private lemma logLik_diff_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 1 < x i) (θ : ℝ) (hθ : 1 < θ)
    (hθ0 : 1 < (n : ℝ) / (∑ i : Fin n, Real.log (x i))) :
    logLik x θ ≤ logLik x ((n : ℝ) / (∑ i : Fin n, Real.log (x i))) := by
  let S : ℝ := ∑ i : Fin n, Real.log (x i)
  let θ0 : ℝ := (n : ℝ) / S
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hSpos : 0 < S := by
    refine Finset.sum_pos (s := Finset.univ) (fun i _ => Real.log_pos (hx i)) ?_
    exact Finset.univ_nonempty
  have hθ0pos : 0 < θ0 := by linarith
  have hθpos : 0 < θ := by linarith
  have hSθ0 : S * θ0 = (n : ℝ) := by
    dsimp [θ0]
    field_simp [hSpos.ne']
  have hlog : Real.log θ - Real.log θ0 ≤ θ / θ0 - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hθpos hθ0pos)
    rwa [Real.log_div hθpos.ne' hθ0pos.ne'] at h
  have hmul : (n : ℝ) * (θ / θ0 - 1) = (θ - θ0) * S := by
    have hdiv : (n : ℝ) / θ0 = S := by
      rw [eq_comm]
      exact (eq_div_iff hθ0pos.ne').mpr (by linarith [hSθ0])
    calc
      (n : ℝ) * (θ / θ0 - 1) = ((n : ℝ) / θ0) * (θ - θ0) := by
        field_simp [hθ0pos.ne']
      _ = S * (θ - θ0) := by rw [hdiv]
      _ = (θ - θ0) * S := by ring
  have hmain : (n : ℝ) * (Real.log θ - Real.log θ0) ≤ (θ - θ0) * S := by
    calc
      (n : ℝ) * (Real.log θ - Real.log θ0) ≤ (n : ℝ) * (θ / θ0 - 1) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
      _ = (θ - θ0) * S := hmul
  have hdiff : logLik x θ - logLik x θ0 =
      (n : ℝ) * (Real.log θ - Real.log θ0) - (θ - θ0) * S := by
    rw [logLik_formula x hx θ hθ, logLik_formula x hx θ0 hθ0]
    dsimp [S, θ0]
    ring
  dsimp [θ0] at hdiff ⊢
  linarith

private lemma logLik_diff_lt {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 1 < x i) (θ : ℝ) (hθ : 1 < θ)
    (hθ0 : 1 < (n : ℝ) / (∑ i : Fin n, Real.log (x i)))
    (hne : θ ≠ (n : ℝ) / (∑ i : Fin n, Real.log (x i))) :
    logLik x θ < logLik x ((n : ℝ) / (∑ i : Fin n, Real.log (x i))) := by
  let S : ℝ := ∑ i : Fin n, Real.log (x i)
  let θ0 : ℝ := (n : ℝ) / S
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hSpos : 0 < S := by
    refine Finset.sum_pos (s := Finset.univ) (fun i _ => Real.log_pos (hx i)) ?_
    exact Finset.univ_nonempty
  have hθ0pos : 0 < θ0 := by linarith
  have hθpos : 0 < θ := by linarith
  have hSθ0 : S * θ0 = (n : ℝ) := by
    dsimp [θ0]
    field_simp [hSpos.ne']
  have hne' : θ ≠ θ0 := by simpa [θ0] using hne
  have hlog : Real.log θ - Real.log θ0 < θ / θ0 - 1 := by
    have hdivne : θ / θ0 ≠ 1 := by
      intro h
      apply hne'
      field_simp [hθ0pos.ne'] at h
      linarith
    have h := Real.log_lt_sub_one_of_pos (div_pos hθpos hθ0pos) hdivne
    rwa [Real.log_div hθpos.ne' hθ0pos.ne'] at h
  have hmul : (n : ℝ) * (θ / θ0 - 1) = (θ - θ0) * S := by
    have hdiv : (n : ℝ) / θ0 = S := by
      rw [eq_comm]
      exact (eq_div_iff hθ0pos.ne').mpr (by linarith [hSθ0])
    calc
      (n : ℝ) * (θ / θ0 - 1) = ((n : ℝ) / θ0) * (θ - θ0) := by
        field_simp [hθ0pos.ne']
      _ = S * (θ - θ0) := by rw [hdiv]
      _ = (θ - θ0) * S := by ring
  have hmain : (n : ℝ) * (Real.log θ - Real.log θ0) < (θ - θ0) * S := by
    calc
      (n : ℝ) * (Real.log θ - Real.log θ0) < (n : ℝ) * (θ / θ0 - 1) :=
        mul_lt_mul_of_pos_left hlog (Nat.cast_pos.mpr hn)
      _ = (θ - θ0) * S := hmul
  have hdiff : logLik x θ - logLik x θ0 =
      (n : ℝ) * (Real.log θ - Real.log θ0) - (θ - θ0) * S := by
    rw [logLik_formula x hx θ hθ, logLik_formula x hx θ0 hθ0]
    dsimp [S, θ0]
    ring
  dsimp [θ0] at hdiff ⊢
  linarith

theorem p3_4 : p3_4_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    exact popMean_formula hθ
  · intro n hn x hx
    dsimp only
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsum_gt : (n : ℝ) < ∑ i : Fin n, x i := by
      have hdiff : ∑ i : Fin n, (x i - 1) = (∑ i : Fin n, x i) - (n : ℝ) := by
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_const, Finset.card_univ]
      have hpos : 0 < ∑ i : Fin n, (x i - 1) := by
        refine Finset.sum_pos (s := Finset.univ) (fun i _ => by linarith [hx i]) ?_
        exact Finset.univ_nonempty
      linarith
    have hm_gt : 1 < sampleMean x := by
      rw [sampleMean]
      rw [one_lt_div (by positivity : (0 : ℝ) < (n : ℝ))]
      exact hsum_gt
    have hm1pos : 0 < sampleMean x - 1 := by linarith
    have hgt : 1 < sampleMean x / (sampleMean x - 1) := by
      rw [lt_div_iff₀ hm1pos]
      linarith
    have hpop : popMean (sampleMean x / (sampleMean x - 1)) = sampleMean x := by
      rw [popMean_formula hgt]
      field_simp [hm1pos.ne']
      ring
    constructor
    · refine ⟨hgt, hpop⟩
    · intro t ht
      have htgt : 1 < t := ht.1
      have htpop : popMean t = sampleMean x := ht.2
      have ht1pos : 0 < t - 1 := by linarith
      rw [popMean_formula htgt] at htpop
      have hEq : t = sampleMean x * (t - 1) := by
        field_simp [ht1pos.ne'] at htpop
        linarith
      have hm1ne : sampleMean x - 1 ≠ 0 := by linarith
      rw [eq_div_iff hm1ne]
      nlinarith [hEq]
  · intro n hn x hx
    dsimp only
    intro hθ0
    set S : ℝ := ∑ i : Fin n, Real.log (x i) with hSdef
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hSpos : 0 < S := by
      rw [hSdef]
      refine Finset.sum_pos (s := Finset.univ) (fun i _ => Real.log_pos (hx i)) ?_
      exact Finset.univ_nonempty
    set θ0 : ℝ := (n : ℝ) / S with hθ0def
    have hθ0gt : 1 < θ0 := hθ0
    have hθ0' : 1 < (n : ℝ) / S := by rw [← hθ0def]; exact hθ0
    have hmax : ∀ θ : ℝ, 1 < θ → logLik x θ ≤ logLik x θ0 := by
      intro θ hθ
      have := logLik_diff_le hn x hx θ hθ hθ0'
      simpa [hSdef, hθ0def] using this
    have hmle : isMLE x θ0 := ⟨hθ0gt, hmax⟩
    refine ⟨hmle, ?_⟩
    intro t ht
    by_contra hne
    have hle1 := ht.2 θ0 hθ0gt
    have hle2 := hmax t ht.1
    have heq : logLik x t = logLik x θ0 := le_antisymm hle2 hle1
    have hne' : t ≠ (n : ℝ) / S := by rw [← hθ0def]; exact hne
    have hlt := logLik_diff_lt hn x hx t ht.1 hθ0' hne'
    have hlt' : logLik x t < logLik x θ0 := by
      simpa [hSdef, hθ0def] using hlt
    linarith

end

end awesome_exams.ma212.final.y2021_fall.p3_4
