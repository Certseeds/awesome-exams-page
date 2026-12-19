module

public import awesome_exams.ma101a.final.y2024_fall.p4.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2024_fall.p4

public section

/-- 第 4 题：设 $f:\mathbb{R}\to\mathbb{R}$ 连续，
$F(x)=\int_0^x f(x^2+t)\,dt$，则对一切 $x$ 有
$$F'(x)=(2x+1)f(x^2+x)-2x f(x^2).$$

证明：令 $H(y)=\int_0^y f(u)\,du$。由换元 $u=x^2+t$（`integral_comp_add_left`）得
$$F(x)=\int_{x^2}^{x^2+x} f(u)\,du
  =\int_0^{x^2+x} f(u)\,du-\int_0^{x^2} f(u)\,du
  =H(x^2+x)-H(x^2).$$
由微积分基本定理，$H$ 在任意 $y$ 处导数为 $f(y)$；再用链式法则与
$(x^2+x)'=2x+1$、$(x^2)'=2x$ 即得结论。 -/
theorem p4 : p4_stmt := by
  intro f hf x
  let H : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, f t
  have hH : ∀ y : ℝ, HasDerivAt H (f y) y := fun y =>
    (hf.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hF_eq : ∀ y : ℝ, F f y = H (y ^ 2 + y) - H (y ^ 2) := by
    intro y
    unfold F
    rw [intervalIntegral.integral_comp_add_left (f := f) (a := 0) (b := y) (d := y ^ 2)]
    simp only [add_zero]
    have hint1 : IntervalIntegrable f MeasureTheory.volume 0 (y ^ 2 + y) :=
      hf.intervalIntegrable 0 (y ^ 2 + y)
    have hint2 : IntervalIntegrable f MeasureTheory.volume 0 (y ^ 2) :=
      hf.intervalIntegrable 0 (y ^ 2)
    exact (intervalIntegral.integral_interval_sub_left
      (f := f) (a := 0) (b := y ^ 2 + y) (c := y ^ 2) hint1 hint2).symm
  have hx1 : HasDerivAt (fun y : ℝ => y ^ 2 + y) (2 * x + 1) x := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h := h1.add (hasDerivAt_id x)
    convert h using 1
    ext y
    simp
  have hx2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hA : HasDerivAt (fun y : ℝ => H (y ^ 2 + y))
      (f (x ^ 2 + x) * (2 * x + 1)) x :=
    HasDerivAt.comp (x := x) (h := fun y : ℝ => y ^ 2 + y) (h₂ := H)
      (hH (x ^ 2 + x)) hx1
  have hB : HasDerivAt (fun y : ℝ => H (y ^ 2))
      (f (x ^ 2) * (2 * x)) x :=
    HasDerivAt.comp (x := x) (h := fun y : ℝ => y ^ 2) (h₂ := H)
      (hH (x ^ 2)) hx2
  have hdiff : HasDerivAt (fun y : ℝ => H (y ^ 2 + y) - H (y ^ 2))
      (f (x ^ 2 + x) * (2 * x + 1) - f (x ^ 2) * (2 * x)) x :=
    hA.sub hB
  have hcongr : (fun y : ℝ => H (y ^ 2 + y) - H (y ^ 2)) = F f := by
    funext y
    exact (hF_eq y).symm
  rw [hcongr] at hdiff
  convert hdiff using 1
  ring

end

end awesome_exams.ma101a.final.y2024_fall.p4
