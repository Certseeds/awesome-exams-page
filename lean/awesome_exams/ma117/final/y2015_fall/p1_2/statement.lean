module

public import awesome_exams.ma117.final.y2015_fall.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p1_2

@[expose] public section

/-!
# MA117 2015 秋 期末 选择题 1-2

原题面：设 $f(x)$ 在 $\mathbb{R}$ 上连续，且 $f(x) \neq 0$，$\varphi(x)$ 在
$\mathbb{R}$ 上有定义且有间断点，则下列说法**不正确**的是
- (A) $\varphi(f(x))$ 必有间断点；
- (B) $[\varphi(x)]^2$ 未必有间断点；
- (C) $f(\varphi(x))$ 未必有间断点；
- (D) $\varphi(x)/f(x)$ 必有间断点。

正确选项为 **(A)**：该断言不正确。反例：取常函数 $f(x)\equiv 1$（连续且处处非零），
$\varphi(x)=1$（$x\ge 0$）、$\varphi(x)=0$（$x<0$），则 $\varphi$ 在 $0$ 处间断，
但 $\varphi(f(x))=\varphi(1)=1$ 为常函数，处处连续，没有间断点。

其余选项均为真：
- (B) 真：取 $\varphi(x)$ 为符号函数（$x\ge 0$ 取 $1$，$x<0$ 取 $-1$），则
  $\varphi$ 在 $0$ 处间断而 $[\varphi(x)]^2\equiv 1$ 连续；
- (C) 真：同 (A) 的常函数 $f\equiv 1$ 例子，$f(\varphi(x))\equiv 1$ 连续；
- (D) 真：因 $f$ 连续且处处非零，$f$ 也无零点；若 $\varphi/f$ 连续，则
  $\varphi=f\cdot(\varphi/f)$ 作为连续函数之积也连续，矛盾，故 $\varphi/f$ 必有间断点。

形式化约定：
- “$f$ 在 $\mathbb{R}$ 上连续”写成 `Continuous f`；
- “$f(x)\ne 0$”写成 `∀ x : ℝ, f x ≠ 0`；
- “$\varphi$ 有间断点”写成 `HasDiscontinuityPoint φ`（见 `defs.lean`），
  即 `∃ x₀, ¬ ContinuousAt φ x₀`；
- 命题合取：证伪选项 (A)，并分别证明选项 (B)、(C)、(D) 为真。
-/

/-- 第 1-2 题（正确选项 A）：选项 (A) 的全称断言不成立，且选项 (B)、(C)、(D)
均成立。 -/
abbrev p1_2_stmt : Prop :=
  ¬ (∀ (f φ : ℝ → ℝ),
      Continuous f →
      (∀ x : ℝ, f x ≠ 0) →
      HasDiscontinuityPoint φ →
      HasDiscontinuityPoint (fun x : ℝ => φ (f x))) ∧
  (∃ φ : ℝ → ℝ,
      HasDiscontinuityPoint φ ∧
      ¬ HasDiscontinuityPoint (fun x : ℝ => (φ x) ^ 2)) ∧
  (∃ (f φ : ℝ → ℝ),
      Continuous f ∧
      (∀ x : ℝ, f x ≠ 0) ∧
      HasDiscontinuityPoint φ ∧
      ¬ HasDiscontinuityPoint (fun x : ℝ => f (φ x))) ∧
  (∀ (f φ : ℝ → ℝ),
      Continuous f →
      (∀ x : ℝ, f x ≠ 0) →
      HasDiscontinuityPoint φ →
      HasDiscontinuityPoint (fun x : ℝ => φ x / f x))

end

end awesome_exams.ma117.final.y2015_fall.p1_2
