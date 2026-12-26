module

public import awesome_exams.ma127.midterm.y2019_spring.p1_4.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_4

@[expose] public section

private lemma coord_deriv (r : ℝ → Fin 3 → ℝ) (hr : ∀ t : ℝ, DifferentiableAt ℝ r t)
    (t : ℝ) (i : Fin 3) :
    DifferentiableAt ℝ (fun s : ℝ => r s i) t :=
  (differentiableAt_pi.mp (hr t)) i

private lemma normSq3_hasDerivAt (r : ℝ → Fin 3 → ℝ)
    (hr : ∀ t : ℝ, DifferentiableAt ℝ r t) (t : ℝ) :
    HasDerivAt (fun s : ℝ => normSq3 (r s))
      (2 * dot3 (r t) (deriv r t)) t := by
  have hcoord : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => (r s i) ^ 2)
      (2 * r t i * deriv (fun s : ℝ => r s i) t) t := by
    intro i
    have hri : DifferentiableAt ℝ (fun s : ℝ => r s i) t := coord_deriv r hr t i
    convert (hri.hasDerivAt.pow 2) using 1
    ring
  have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin 3, (r s i) ^ 2)
      (∑ i : Fin 3, 2 * r t i * deriv (fun s : ℝ => r s i) t) t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact hcoord i
  have hdpi : deriv r t = fun i : Fin 3 => deriv (fun s : ℝ => r s i) t :=
    deriv_pi (fun i => coord_deriv r hr t i)
  have hdeq : (∑ i : Fin 3, 2 * r t i * deriv (fun s : ℝ => r s i) t) =
      2 * dot3 (r t) (deriv r t) := by
    rw [dot3, hdpi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum' : HasDerivAt (fun s : ℝ => ∑ i : Fin 3, (r s i) ^ 2)
      (2 * dot3 (r t) (deriv r t)) t := by
    rw [← hdeq]
    exact hsum
  simpa [normSq3] using hsum'

theorem p1_4 : p1_4_stmt := by
  intro r hr hperp
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => normSq3 (r s))
      (2 * dot3 (r t) (deriv r t)) t := normSq3_hasDerivAt r hr
  have hdiff : Differentiable ℝ (fun s : ℝ => normSq3 (r s)) :=
    fun t => (hd t).differentiableAt
  have hzero : ∀ t : ℝ, deriv (fun s : ℝ => normSq3 (r s)) t = 0 := by
    intro t
    rw [(hd t).deriv, hperp t]
    ring
  refine ⟨normSq3 (r 0), fun t => ?_⟩
  exact (is_const_of_deriv_eq_zero hdiff hzero 0 t).symm

end

end awesome_exams.ma127.midterm.y2019_spring.p1_4
