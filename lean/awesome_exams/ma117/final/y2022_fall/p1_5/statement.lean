module

public import awesome_exams.ma117.final.y2022_fall.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_5

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-5 题（选择题）

原题面：设 $a<0<b$，$f$ 在 $(a,b)$ 上连续，定义
$$F(x)=\begin{cases}\dfrac{\int_0^x f(t)\,dt}{x},&x\ne0,\\ 0,&x=0.\end{cases}$$
下列哪个说法一定正确？
(A) $F$ 在 $(a,b)$ 上可导且 $F'$ 在 $x=0$ 不连续；
(B) $F$ 在 $(a,b)$ 上可导且 $F'$ 在 $x=0$ 连续；
(C) $F$ 在 $(a,b)$ 上不可导且 $F$ 在 $x=0$ 连续；
(D) 以上说法都不对。

正确选项：(D)。

命题 `p1_5_stmt` 断言：对任意 $a<0<b$，分别存在满足题设的连续函数 $f$
使得 (A)、(B)、(C) 各自不成立，即三项均非必然正确（详见 `defs.lean` 的
反例分析）。

说明：原卷 $x=0$ 处确定义为 $F(0)=0$，而
$\lim_{x\to0}F(x)=\lim_{x\to0}\frac1x\int_0^x f(t)\,dt=f(0)$，
一般连续 $f$ 下两者并不一致（仅当 $f(0)=0$ 时 $F$ 在 $0$ 连续）。
即使将 $F(0)$ 改为 $f(0)$，在仅假设 $f$ 连续的条件下，$F$ 在 $0$ 处仍未必可导
（例如 $f(t)=\sqrt{|t|}$ 使 $F$ 在 $0$ 不可导，而 $f\equiv0$ 使 $F$ 处处光滑），
因此 (A)、(B)、(C) 均非必然正确，答案仍为 (D)。
-/

/-- 第 1-5 题（正确选项 (D)）：对任意 $a<0<b$，(A)(B)(C) 各自都有满足
题设的反例，因而没有一项“一定正确”。 -/
abbrev p1_5_stmt : Prop :=
  ∀ a b : ℝ, a < 0 → 0 < b →
    (∃ f : ℝ → ℝ,
      ContinuousOn f (Set.Ioo a b) ∧ ¬ OptionA1_5 a b f) ∧
    (∃ f : ℝ → ℝ,
      ContinuousOn f (Set.Ioo a b) ∧ ¬ OptionB1_5 a b f) ∧
    (∃ f : ℝ → ℝ,
      ContinuousOn f (Set.Ioo a b) ∧ ¬ OptionC1_5 a b f)

end

end awesome_exams.ma117.final.y2022_fall.p1_5
