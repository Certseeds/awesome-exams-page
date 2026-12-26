module

public import awesome_exams.ma212.final.y2022_spring.p1_1.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p1_1

open MeasureTheory

public section

private abbrev Coin3 := Bool × Bool × Bool

private noncomputable def unifCoin3 : Measure Coin3 :=
  (8 : ENNReal)⁻¹ • Measure.sum (fun p : Coin3 => Measure.dirac p)

private lemma unifCoin3_apply (s : Set Coin3) [DecidablePred (· ∈ s)] :
    unifCoin3 s = (8 : ENNReal)⁻¹ * (Finset.univ.filter (· ∈ s)).card := by
  unfold unifCoin3
  rw [smul_apply, smul_eq_mul, Measure.sum_apply_of_countable]
  congr 1
  simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
    Pi.one_apply, tsum_fintype, Finset.sum_boole]

private lemma unifCoin3_prob : IsProbabilityMeasure unifCoin3 := by
  constructor
  rw [unifCoin3_apply]
  have hcard : (Finset.univ.filter (fun _ : Coin3 => True)).card = 8 := by decide
  change (8 : ENNReal)⁻¹ * ((Finset.univ.filter (fun _ : Coin3 => True)).card : ENNReal) = 1
  rw [hcard]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma coin3_card_eq (s : Set Coin3) [DecidablePred (· ∈ s)] (k : ℕ)
    (hk : (Finset.univ.filter (· ∈ s)).card = k) :
    unifCoin3 s = (k : ENNReal) / 8 := by
  rw [unifCoin3_apply, hk, div_eq_mul_inv, mul_comm]

private lemma coin3_model :
    let μ := unifCoin3
    let A : Set Coin3 := {p | p.1 = true}
    let B : Set Coin3 := {p | p.2.1 = true}
    let C : Set Coin3 := {p | p.2.2 = true}
    mutualIndep μ A B C ∧ ¬ optionB μ A B C ∧ ¬ optionC μ A B C ∧ ¬ optionD μ A B C := by
  dsimp only
  let A : Set Coin3 := {p | p.1 = true}
  let B : Set Coin3 := {p | p.2.1 = true}
  let C : Set Coin3 := {p | p.2.2 = true}
  have hA : unifCoin3 A = 4 / 8 := coin3_card_eq A 4 (by decide)
  have hB : unifCoin3 B = 4 / 8 := coin3_card_eq B 4 (by decide)
  have hC : unifCoin3 C = 4 / 8 := coin3_card_eq C 4 (by decide)
  have hAB : unifCoin3 (A ∩ B) = 2 / 8 := coin3_card_eq (A ∩ B) 2 (by decide)
  have hAC : unifCoin3 (A ∩ C) = 2 / 8 := coin3_card_eq (A ∩ C) 2 (by decide)
  have hBC : unifCoin3 (B ∩ C) = 2 / 8 := coin3_card_eq (B ∩ C) 2 (by decide)
  have hABC : unifCoin3 (A ∩ B ∩ C) = 1 / 8 := by
    simpa using coin3_card_eq (A ∩ B ∩ C) 1 (by decide)
  have hAuB : unifCoin3 (A ∪ B) = 6 / 8 := coin3_card_eq (A ∪ B) 6 (by decide)
  have hAuC : unifCoin3 (A ∪ C) = 6 / 8 := coin3_card_eq (A ∪ C) 6 (by decide)
  have hAuBuC : unifCoin3 ((A ∪ B) ∩ (A ∪ C)) = 5 / 8 :=
    coin3_card_eq ((A ∪ B) ∩ (A ∪ C)) 5 (by decide)
  have hmut : mutualIndep unifCoin3 A B C := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · unfold indepEvents; rw [hAB, hA, hB]
      rw [show (4 / 8 : ENNReal) * (4 / 8) = 2 / 8 by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num]
    · unfold indepEvents; rw [hAC, hA, hC]
      rw [show (4 / 8 : ENNReal) * (4 / 8) = 2 / 8 by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num]
    · unfold indepEvents; rw [hBC, hB, hC]
      rw [show (4 / 8 : ENNReal) * (4 / 8) = 2 / 8 by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num]
    · rw [hABC, hA, hB, hC]
      rw [show (4 / 8 : ENNReal) * (4 / 8) * (4 / 8) = 1 / 8 by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num]
  refine ⟨hmut, ?_, ?_, ?_⟩
  · unfold optionB indepEvents
    rw [show (A ∩ B) ∩ (A ∪ C) = A ∩ B by ext p; simp, hAB, hAuC]
    intro h; have hr := congrArg ENNReal.toReal h; norm_num at hr
  · unfold optionC indepEvents
    rw [show (A ∩ B) ∩ (A ∩ C) = A ∩ B ∩ C by ext p; simp; tauto, hABC, hAB, hAC]
    intro h; have hr := congrArg ENNReal.toReal h; norm_num at hr
  · unfold optionD indepEvents
    rw [hAuBuC, hAuB, hAuC]
    intro h; have hr := congrArg ENNReal.toReal h; norm_num at hr

theorem p1_1 : p1_1_stmt := by
  have : IsProbabilityMeasure unifCoin3 := unifCoin3_prob
  obtain ⟨hmut, hnB, hnC, hnD⟩ := coin3_model
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ μ _ A B C hA hB hC hpair
    obtain ⟨hAB, hAC, hBC⟩ := hpair
    unfold mutualIndep optionA indepEvents
    simp only [Set.inter_assoc, mul_assoc]
    rw [hBC]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨⟨hAB, hAC, hBC⟩, h⟩
  · intro hB
    exact hnB ((hB unifCoin3 _ _ _ .of_discrete .of_discrete .of_discrete hmut.1).mp hmut)
  · intro hC
    exact hnC ((hC unifCoin3 _ _ _ .of_discrete .of_discrete .of_discrete hmut.1).mp hmut)
  · intro hD
    exact hnD ((hD unifCoin3 _ _ _ .of_discrete .of_discrete .of_discrete hmut.1).mp hmut)

end

end awesome_exams.ma212.final.y2022_spring.p1_1
