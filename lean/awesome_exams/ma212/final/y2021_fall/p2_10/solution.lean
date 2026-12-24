module

public import awesome_exams.ma212.final.y2021_fall.p2_10.statement
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2021_fall.p2_10

open MeasureTheory ProbabilityTheory

public section

private lemma binom_weight_sum (m : ℕ) (p : unitInterval) :
    (∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) = 1 := by
  have h := add_pow (p : ℝ) (1 - (p : ℝ)) m
  rw [show (p : ℝ) + (1 - (p : ℝ)) = 1 by ring, one_pow] at h
  calc
    (∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) =
        ∑ k ∈ Finset.range (m + 1),
          (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * (m.choose k : ℝ) := by
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = 1 := h.symm

private lemma binom_first_sum (n : ℕ) (p : unitInterval) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (k : ℝ)) =
      (p : ℝ) * (n : ℝ) := by
  have h_int : (∫ x : ℝ, x ∂(binomReal n p)) = (p : ℝ) * (n : ℝ) := by
    have h : HasLaw (id : ℝ → ℝ) (binomReal n p) (binomReal n p) := HasLaw.id
    simpa using integral_of_hasLaw_binomial (P := binomReal n p)
      (X := (id : ℝ → ℝ)) (p := p) (n := n) h
  have h_map : (∫ x : ℝ, x ∂(binomReal n p)) =
      ∑ k ∈ Finset.Iic n,
        ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * (k : ℝ) := by
    have h := integral_map_cast_binomial (R := ℝ) (n := n) (p := p) (f := fun x : ℝ => x)
    simpa [binomReal, smul_eq_mul] using h
  rw [← Nat.range_succ_eq_Iic n] at h_map
  exact h_map.symm.trans h_int

private lemma binom_factorial_sum (n : ℕ) (p : unitInterval) :
    (∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) *
        ((k : ℝ) * ((k : ℝ) - 1))) =
      (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 := by
  rcases n with _ | _ | m
  · norm_num
  · norm_num [Finset.sum_range_succ]
  let f : ℕ → ℝ := fun k =>
    (((m + 2).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m + 2 - k)) *
      ((k : ℝ) * ((k : ℝ) - 1))
  change (∑ k ∈ Finset.range (m + 2 + 1), f k) =
    ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (p : ℝ) ^ 2
  have hgoal : ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (p : ℝ) ^ 2 =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * (p : ℝ) ^ 2 := by
    push_cast
    ring
  rw [hgoal]
  have hdrop : (∑ k ∈ Finset.range (m + 3), f k) =
      ∑ k ∈ Finset.range (m + 1), f (k + 2) := by
    calc
      (∑ k ∈ Finset.range (m + 3), f k) =
          ∑ k ∈ Finset.range (m + 2), f (k + 1) + f 0 :=
            Finset.sum_range_succ' f (m + 2)
      _ = ((∑ k ∈ Finset.range (m + 1), f (k + 2)) + f 1) + f 0 := by
            rw [Finset.sum_range_succ' (fun k => f (k + 1)) (m + 1)]
      _ = ∑ k ∈ Finset.range (m + 1), f (k + 2) := by
            have hf0 : f 0 = 0 := by simp [f]
            have hf1 : f 1 = 0 := by simp [f]
            rw [hf0, hf1]
            ring
  rw [show m + 2 + 1 = m + 3 by omega] at *
  rw [hdrop]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      f (k + 2) = (((m : ℝ) + 2) * ((m : ℝ) + 1) * (p : ℝ) ^ 2) *
        ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) := by
    intro k hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : m + 2 - (k + 2) = m - k := by omega
    have hchoose : ((m + 2).choose (k + 2) : ℝ) * (((k : ℝ) + 2) * ((k : ℝ) + 1)) =
        (((m : ℝ) + 2) * ((m : ℝ) + 1)) * (m.choose k : ℝ) := by
      have hnat : (m + 2).choose (k + 2) * (k + 2).choose 2 =
          (m + 2).choose 2 * m.choose k := by
        have h := Nat.choose_mul (n := m + 2) (k := k + 2) (s := 2) (by omega)
        simpa using h
      have hk2 : (((k + 2).choose 2 : ℕ) : ℝ) =
          ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 := by
        rw [Nat.cast_choose_two]
        push_cast
        ring
      have hm2 : (((m + 2).choose 2 : ℕ) : ℝ) =
          ((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 := by
        rw [Nat.cast_choose_two]
        push_cast
        ring
      have hcast : ((m + 2).choose (k + 2) : ℝ) * (((k + 2).choose 2 : ℕ) : ℝ) =
          (((m + 2).choose 2 : ℕ) : ℝ) * (m.choose k : ℝ) := by
        exact_mod_cast hnat
      rw [hk2, hm2] at hcast
      have h2 := congrArg (fun t : ℝ => 2 * t) hcast
      ring_nf at h2 ⊢
      exact h2
    have hkcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have hpowp : (p : ℝ) ^ (k + 2) = (p : ℝ) ^ 2 * (p : ℝ) ^ k := by
      rw [pow_add]
      ring
    calc
      f (k + 2) =
          (((m + 2).choose (k + 2) : ℝ) * (p : ℝ) ^ (k + 2) *
              (1 - (p : ℝ)) ^ (m + 2 - (k + 2))) *
            (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) := rfl
      _ = ((((m + 2).choose (k + 2) : ℝ) * (((k : ℝ) + 2) * ((k : ℝ) + 1))) *
              ((p : ℝ) ^ 2 * (p : ℝ) ^ k)) *
            (1 - (p : ℝ)) ^ (m - k) := by
            rw [hsub, hkcast, hpowp]
            ring
      _ = ((((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.choose k : ℝ)) *
              ((p : ℝ) ^ 2 * (p : ℝ) ^ k)) *
            (1 - (p : ℝ)) ^ (m - k) := by
            rw [hchoose]
      _ = (((m : ℝ) + 2) * ((m : ℝ) + 1) * (p : ℝ) ^ 2) *
            ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) := by
            ring
  calc
    (∑ k ∈ Finset.range (m + 1), f (k + 2)) =
        ∑ k ∈ Finset.range (m + 1),
          (((m : ℝ) + 2) * ((m : ℝ) + 1) * (p : ℝ) ^ 2) *
            ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) := by
          exact Finset.sum_congr rfl hterm
    _ = (((m : ℝ) + 2) * ((m : ℝ) + 1) * (p : ℝ) ^ 2) *
          (∑ k ∈ Finset.range (m + 1),
            ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))) := by
          rw [Finset.mul_sum]
    _ = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (p : ℝ) ^ 2 := by
          rw [binom_weight_sum m p, mul_one]

private lemma binom_square_sum (n : ℕ) (p : unitInterval) :
    (∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * (k : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (p : ℝ) * (n : ℝ) := by
  have hfac := binom_factorial_sum n p
  have hfirst := binom_first_sum n p
  have hpoint : ∀ k : ℕ,
      ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * (k : ℝ) ^ 2 =
        ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) *
            ((k : ℝ) * ((k : ℝ) - 1)) +
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * (k : ℝ) := by
    intro k
    ring
  calc
    (∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * (k : ℝ) ^ 2) =
        ∑ k ∈ Finset.range (n + 1),
          (((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) *
              ((k : ℝ) * ((k : ℝ) - 1)) +
            ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * (k : ℝ)) := by
          exact Finset.sum_congr rfl fun k _ => hpoint k
    _ = (∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) *
            ((k : ℝ) * ((k : ℝ) - 1))) +
        (∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * (k : ℝ)) := by
          rw [Finset.sum_add_distrib]
    _ = (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (p : ℝ) * (n : ℝ) := by
          rw [hfac, hfirst]

private lemma integral_binomReal_sq (n : ℕ) (p : unitInterval) :
    (∫ x : ℝ, x ^ 2 ∂(binomReal n p)) =
      (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (n : ℝ) * (p : ℝ) := by
  have h_map : (∫ x : ℝ, x ^ 2 ∂(binomReal n p)) =
      ∑ k ∈ Finset.Iic n,
        ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * (k : ℝ) ^ 2 := by
    have h := integral_map_cast_binomial (R := ℝ) (n := n) (p := p)
      (f := fun x : ℝ => x ^ 2)
    simpa [binomReal, smul_eq_mul] using h
  rw [← Nat.range_succ_eq_Iic n] at h_map
  rw [h_map, binom_square_sum n p]
  ring

private lemma integral_id_binomReal (n : ℕ) (p : unitInterval) :
    (∫ x : ℝ, x ∂(binomReal n p)) = (p : ℝ) * (n : ℝ) := by
  have h : HasLaw (id : ℝ → ℝ) (binomReal n p) (binomReal n p) := HasLaw.id
  simpa using integral_of_hasLaw_binomial (P := binomReal n p)
    (X := (id : ℝ → ℝ)) (p := p) (n := n) h

private lemma variance_id_binomReal (n : ℕ) (p : unitInterval) :
    variance (id : ℝ → ℝ) (binomReal n p) =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  haveI : IsProbabilityMeasure (binomReal n p) := by
    constructor
    simp [binomReal]
  have hmem : MemLp (id : ℝ → ℝ) 2 (binomReal n p) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    have h := integrable_map_cast_binomial (R := ℝ) (n := n) (p := p)
      (f := fun x : ℝ => x ^ 2)
    simpa [binomReal, Pi.pow_apply] using h
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_id_binomReal, integral_binomReal_sq]
  ring

private lemma integral_sampleVariance_eq_variance
    {m : ℕ} (hm : 2 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin m → Ω → ℝ) (i0 : Fin m)
    (hIndep : iIndepFun X P)
    (hLp : ∀ i : Fin m, MemLp (X i) 2 P)
    (hmean : ∀ i : Fin m, (∫ ω, X i ω ∂P) = (∫ ω, X i0 ω ∂P))
    (hvar : ∀ i : Fin m, variance (X i) P = variance (X i0) P) :
    (∫ ω, sampleVariance X ω ∂P) = variance (X i0) P := by
  let mR : ℝ := (m : ℝ)
  have hmpos : 0 < mR := by
    dsimp [mR]
    exact_mod_cast (by omega : 0 < m)
  have hmne : mR ≠ 0 := hmpos.ne'
  have hm1 : 0 < mR - 1 := by
    dsimp [mR]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm1ne : mR - 1 ≠ 0 := hm1.ne'
  let c : ℝ := ∫ ω, X i0 ω ∂P
  let v : ℝ := variance (X i0) P
  have hXi_int : ∀ i : Fin m, Integrable (X i) P := fun i => (hLp i).integrable one_le_two
  have hfun_sampleMean : sampleMean X =
      fun ω => mR⁻¹ * (∑ i : Fin m, X i ω) := by
    funext ω
    rw [sampleMean, div_eq_mul_inv, mul_comm]
  have hmean_sampleMean : (∫ ω, sampleMean X ω ∂P) = c := by
    rw [hfun_sampleMean, integral_const_mul, integral_finsetSum]
    · have hsum : (∑ i : Fin m, (∫ ω, X i ω ∂P)) = mR * c := by
        calc
          (∑ i : Fin m, (∫ ω, X i ω ∂P)) =
              ∑ _i : Fin m, (∫ ω, X i0 ω ∂P) := by
                exact Finset.sum_congr rfl fun i _ => hmean i
          _ = (Finset.univ : Finset (Fin m)).card • (∫ ω, X i0 ω ∂P) := by
                rw [Finset.sum_const]
          _ = mR * c := by
                rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]
      field_simp [hmne]
    · intro i _
      exact hXi_int i
  have hsum_memLp : MemLp (fun ω : Ω => ∑ i : Fin m, X i ω) 2 P :=
    memLp_finsetSum Finset.univ (fun i _ => hLp i)
  have hsample_memLp : MemLp (sampleMean X) 2 P := by
    rw [hfun_sampleMean]
    exact hsum_memLp.const_mul mR⁻¹
  have hvar_sum : variance (fun ω : Ω => ∑ i : Fin m, X i ω) P =
      ∑ i : Fin m, variance (X i) P := by
    have hpw : Set.Pairwise ((Finset.univ : Finset (Fin m)) : Set (Fin m))
        (fun i j => X i ⟂ᵢ[P] X j) := by
      intro i _ j _ hij
      exact hIndep.indepFun hij
    have h := IndepFun.variance_sum (X := X) (μ := P)
      (s := Finset.univ) (fun i _ => hLp i) hpw
    have hfunsum : (fun ω : Ω => ∑ i : Fin m, X i ω) =
        ∑ i : Fin m, X i := by
      funext ω
      simp [Finset.sum_apply]
    rw [← hfunsum] at h
    exact h
  have hvar_sampleMean : variance (sampleMean X) P = v / mR := by
    rw [hfun_sampleMean, variance_const_mul, hvar_sum]
    have hvsum : (∑ i : Fin m, variance (X i) P) = mR * v := by
      calc
        (∑ i : Fin m, variance (X i) P) =
            ∑ _i : Fin m, variance (X i0) P := by
              exact Finset.sum_congr rfl fun i _ => hvar i
        _ = (Finset.univ : Finset (Fin m)).card • variance (X i0) P := by
              rw [Finset.sum_const]
        _ = mR * v := by
              rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hvsum]
    dsimp [v]
    field_simp [hmne]
  have hsample_center_int : (∫ ω, (sampleMean X ω - c) ^ 2 ∂P) =
      variance (sampleMean X) P := by
    have h := variance_eq_integral (μ := P) (X := sampleMean X)
      hsample_memLp.aemeasurable
    rw [hmean_sampleMean] at h
    exact h.symm
  have hident : ∀ ω : Ω,
      (∑ i : Fin m, (X i ω - sampleMean X ω) ^ 2) =
        (∑ i : Fin m, (X i ω - c) ^ 2) - mR * (sampleMean X ω - c) ^ 2 := by
    intro ω
    have hsumX : (∑ i : Fin m, X i ω) = mR * sampleMean X ω := by
      rw [sampleMean, div_eq_mul_inv]
      dsimp [mR]
      field_simp [hmne]
    have hexpand_bar : (∑ i : Fin m, (X i ω - sampleMean X ω) ^ 2) =
        (∑ i : Fin m, (X i ω) ^ 2) - 2 * sampleMean X ω * (∑ i : Fin m, X i ω) +
          mR * (sampleMean X ω) ^ 2 := by
      calc
        (∑ i : Fin m, (X i ω - sampleMean X ω) ^ 2) =
            ∑ i : Fin m, ((X i ω) ^ 2 - 2 * sampleMean X ω * X i ω +
              (sampleMean X ω) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ = (∑ i : Fin m, (X i ω) ^ 2) -
              (∑ i : Fin m, 2 * sampleMean X ω * X i ω) +
              (∑ i : Fin m, (sampleMean X ω) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin m, (X i ω) ^ 2) -
              2 * sampleMean X ω * (∑ i : Fin m, X i ω) +
              mR * (sampleMean X ω) ^ 2 := by
              have h1 : (∑ i : Fin m, 2 * sampleMean X ω * X i ω) =
                  2 * sampleMean X ω * (∑ i : Fin m, X i ω) := by
                rw [Finset.mul_sum]
              have h2 : (∑ i : Fin m, (sampleMean X ω) ^ 2) =
                  mR * (sampleMean X ω) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [h1, h2]
    have hexpand_c : (∑ i : Fin m, (X i ω - c) ^ 2) =
        (∑ i : Fin m, (X i ω) ^ 2) - 2 * c * (∑ i : Fin m, X i ω) + mR * c ^ 2 := by
      calc
        (∑ i : Fin m, (X i ω - c) ^ 2) =
            ∑ i : Fin m, ((X i ω) ^ 2 - 2 * c * X i ω + c ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ = (∑ i : Fin m, (X i ω) ^ 2) -
              (∑ i : Fin m, 2 * c * X i ω) + (∑ i : Fin m, c ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin m, (X i ω) ^ 2) - 2 * c * (∑ i : Fin m, X i ω) + mR * c ^ 2 := by
              have h1 : (∑ i : Fin m, 2 * c * X i ω) =
                  2 * c * (∑ i : Fin m, X i ω) := by
                rw [Finset.mul_sum]
              have h2 : (∑ i : Fin m, c ^ 2) = mR * c ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [h1, h2]
    rw [hexpand_bar, hexpand_c, hsumX]
    ring
  have hYmem : ∀ i : Fin m, MemLp (fun ω : Ω => X i ω - c) 2 P :=
    fun i => (hLp i).sub (memLp_const c)
  have hsample_c_memLp : MemLp (fun ω : Ω => sampleMean X ω - c) 2 P :=
    hsample_memLp.sub (memLp_const c)
  have hsumY_int : Integrable
      (fun ω : Ω => ∑ i : Fin m, (X i ω - c) ^ 2) P :=
    integrable_finsetSum Finset.univ (fun i _ => (hYmem i).integrable_sq)
  have hsample_c_int : Integrable (fun ω : Ω => mR * (sampleMean X ω - c) ^ 2) P :=
    (hsample_c_memLp.integrable_sq).const_mul mR
  have hint_i : ∀ i : Fin m, (∫ ω, (X i ω - c) ^ 2 ∂P) = v := by
    intro i
    have h := variance_eq_integral (μ := P) (X := X i) (hLp i).aemeasurable
    rw [hmean i] at h
    rw [← h, hvar i]
  have hIntLHS : (∫ ω, (∑ i : Fin m, (X i ω - sampleMean X ω) ^ 2) ∂P) =
      (mR - 1) * v := by
    have hcongr : (∫ ω, (∑ i : Fin m, (X i ω - sampleMean X ω) ^ 2) ∂P) =
        (∫ ω, ((∑ i : Fin m, (X i ω - c) ^ 2) -
          mR * (sampleMean X ω - c) ^ 2) ∂P) :=
      integral_congr_ae (ae_of_all _ hident)
    rw [hcongr, integral_sub hsumY_int hsample_c_int, integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ => (hYmem i).integrable_sq)]
    have hsum_i : (∑ i : Fin m, (∫ ω, (X i ω - c) ^ 2 ∂P)) = mR * v := by
      calc
        (∑ i : Fin m, (∫ ω, (X i ω - c) ^ 2 ∂P)) =
            ∑ _i : Fin m, v := by
              exact Finset.sum_congr rfl fun i _ => hint_i i
        _ = (Finset.univ : Finset (Fin m)).card • v := by rw [Finset.sum_const]
        _ = mR * v := by
              rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_i, hsample_center_int, hvar_sampleMean]
    field_simp [hmne]
  have hsample_def : sampleVariance X =
      fun ω => (mR - 1)⁻¹ * (∑ i : Fin m, (X i ω - sampleMean X ω) ^ 2) := by
    funext ω
    rw [sampleVariance, div_eq_mul_inv]
    simp only [mR]
    ring
  rw [hsample_def, integral_const_mul, hIntLHS]
  dsimp [v]
  field_simp [hm1ne]

theorem p2_10 : p2_10_stmt := by
  intro n p m hm Ω _ P hP X hIndep hLaw
  let i0 : Fin m := ⟨0, by omega⟩
  have hLp : ∀ i : Fin m, MemLp (X i) 2 P := by
    intro i
    have hmem_id : MemLp (id : ℝ → ℝ) 2 (binomReal n p) := by
      rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
      have h := integrable_map_cast_binomial (R := ℝ) (n := n) (p := p)
        (f := fun x : ℝ => x ^ 2)
      simpa [binomReal, Pi.pow_apply] using h
    exact (hLaw i).memLp hmem_id
  have hmean : ∀ i : Fin m, (∫ ω, X i ω ∂P) = (∫ ω, X i0 ω ∂P) := by
    intro i
    rw [(hLaw i).integral_eq, (hLaw i0).integral_eq, integral_id_binomReal]
  have hvar : ∀ i : Fin m, variance (X i) P = variance (X i0) P := by
    intro i
    rw [(hLaw i).variance_eq, (hLaw i0).variance_eq]
  have hmean_sample : (∫ ω, sampleMean X ω ∂P) = (p : ℝ) * (n : ℝ) := by
    have hXi_int : ∀ i : Fin m, Integrable (X i) P := fun i => (hLp i).integrable one_le_two
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hfun : sampleMean X = fun ω => ((m : ℝ))⁻¹ * (∑ i : Fin m, X i ω) := by
      funext ω
      rw [sampleMean, div_eq_mul_inv, mul_comm]
    rw [hfun, integral_const_mul, integral_finsetSum]
    · have hsum : (∑ i : Fin m, (∫ ω, X i ω ∂P)) =
          (m : ℝ) * ((p : ℝ) * (n : ℝ)) := by
        calc
          (∑ i : Fin m, (∫ ω, X i ω ∂P)) =
              ∑ _i : Fin m, ((p : ℝ) * (n : ℝ)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [(hLaw i).integral_eq, integral_id_binomReal]
          _ = (Finset.univ : Finset (Fin m)).card • ((p : ℝ) * (n : ℝ)) := by
                rw [Finset.sum_const]
          _ = (m : ℝ) * ((p : ℝ) * (n : ℝ)) := by
                rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]
      field_simp [hmpos.ne']
    · intro i _
      exact hXi_int i
  have hvar_samp : (∫ ω, sampleVariance X ω ∂P) = variance (X i0) P :=
    integral_sampleVariance_eq_variance hm P X i0 hIndep hLp hmean hvar
  have hvar_val : variance (X i0) P = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    rw [(hLaw i0).variance_eq, variance_id_binomReal]
  have hInt : (∫ ω, (sampleMean X ω - sampleVariance X ω) ∂P) =
      (∫ ω, sampleMean X ω ∂P) - (∫ ω, sampleVariance X ω ∂P) := by
    have hXi_int : ∀ i : Fin m, Integrable (X i) P := fun i => (hLp i).integrable one_le_two
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsum_int : Integrable (fun ω => ∑ i : Fin m, X i ω) P :=
      integrable_finsetSum Finset.univ (fun i _ => hXi_int i)
    have hmean_int : Integrable (sampleMean X) P := by
      have hfun : sampleMean X = fun ω => ((m : ℝ))⁻¹ * (∑ i : Fin m, X i ω) := by
        funext ω
        rw [sampleMean, div_eq_mul_inv, mul_comm]
      rw [hfun]
      exact hsum_int.const_mul _
    -- need sampleVariance integrable; use integrable of sum squares times constant
    have hsum_sq_int : Integrable
        (fun ω : Ω => ∑ i : Fin m, (X i ω - sampleMean X ω) ^ 2) P := by
      have hmean_memLp : MemLp (sampleMean X) 2 P := by
        have hsum_mem : MemLp (fun ω : Ω => ∑ i : Fin m, X i ω) 2 P :=
          memLp_finsetSum Finset.univ (fun i _ => hLp i)
        have hfun : sampleMean X = fun ω => ((m : ℝ))⁻¹ * (∑ i : Fin m, X i ω) := by
          funext ω
          rw [sampleMean, div_eq_mul_inv, mul_comm]
        rw [hfun]
        exact hsum_mem.const_mul _
      exact integrable_finsetSum Finset.univ (fun i _ =>
        ((hLp i).sub hmean_memLp).integrable_sq)
    have hm1 : 0 < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hsamp_int : Integrable (sampleVariance X) P := by
      have hfun : sampleVariance X = fun ω =>
          (((m : ℝ) - 1)⁻¹) * (∑ i : Fin m, (X i ω - sampleMean X ω) ^ 2) := by
        funext ω
        rw [sampleVariance, div_eq_mul_inv, mul_comm]
      rw [hfun]
      exact hsum_sq_int.const_mul _
    exact integral_sub hmean_int hsamp_int
  rw [hInt, hmean_sample, hvar_samp, hvar_val]
  field_simp
  ring

end

end awesome_exams.ma212.final.y2021_fall.p2_10
