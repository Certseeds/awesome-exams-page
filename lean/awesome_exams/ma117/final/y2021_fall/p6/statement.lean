module

public import awesome_exams.ma117.final.y2021_fall.p6.defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p6

@[expose] public section

/-!
# MA117 2021 秋 期末 第 6 题（解答题）

原题面：在半径为 $R$ 的圆内接等腰三角形中，周长最大可能是多少？请说明理由。

答案：最大周长为 $3\sqrt3\,R$，由等边三角形取得。

命题 `p6_stmt` 断言：对任意半径 $R>0$，
1. 对上述参数化下的所有内接等腰三角形（$\theta\in[0,\pi]$），周长不超过
   $3\sqrt3\,R$；
2. 在参数族 $[0,\pi]$ 上，周长达到 $3\sqrt3\,R$ 当且仅当 $\theta=\pi/3$；
3. 对任意圆内接等腰三角形（三点均在圆 $x^2+y^2=R^2$ 上且 $AB=AC$），周长不超过
   $3\sqrt3\,R$；
4. 当 $\theta=\pi/3$ 时三条边长均为 $\sqrt3\,R$，即为等边三角形；
5. $\theta=\pi/3$ 时周长为 $3\sqrt3\,R$，达到上界。
-/

/-- 第 6 题：圆内接等腰三角形周长最大值为 $3\sqrt3\,R$，且唯一由等边三角形取得。 -/
abbrev p6_stmt : Prop :=
  ∀ R : ℝ, 0 < R →
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      perim6 R θ ≤ 3 * Real.sqrt 3 * R) ∧
    (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      perim6 R θ = 3 * Real.sqrt 3 * R ↔ θ = Real.pi / 3) ∧
    (∀ A B C : ℝ × ℝ,
      A.1 ^ 2 + A.2 ^ 2 = R ^ 2 →
      B.1 ^ 2 + B.2 ^ 2 = R ^ 2 →
      C.1 ^ 2 + C.2 ^ 2 = R ^ 2 →
      euclidDist A B = euclidDist A C →
      euclidDist A B + euclidDist A C + euclidDist B C ≤
        3 * Real.sqrt 3 * R) ∧
    (euclidDist (triA R) (triB R (Real.pi / 3)) = Real.sqrt 3 * R ∧
      euclidDist (triA R) (triC R (Real.pi / 3)) = Real.sqrt 3 * R ∧
      euclidDist (triB R (Real.pi / 3)) (triC R (Real.pi / 3)) =
        Real.sqrt 3 * R) ∧
    perim6 R (Real.pi / 3) = 3 * Real.sqrt 3 * R

end

end awesome_exams.ma117.final.y2021_fall.p6
