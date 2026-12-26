module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-4

原题面：设随机变量 $X,Y$ 独立且都服从指数分布 $\mathrm{EXP}(\lambda)$，
密度 $f_X(x)=\begin{cases}\lambda e^{-\lambda x},&x>0\\0,&x\le0\end{cases}$，
则 $\min(X,Y)$ 的分布为 $\underline{\quad\quad\quad}$（写出分布及参数）。

答案：$\mathrm{EXP}(2\lambda)$。对 $\lambda>0$ 与 $t\ge0$，
$$P(\min(X,Y)>t)=P(X>t,Y>t)
=P(X>t)P(Y>t)=e^{-\lambda t}e^{-\lambda t}=e^{-2\lambda t},$$
故 $\min(X,Y)$ 的尾部与参数 $2\lambda$ 的指数分布一致。
-/

/-- 填空题 2-4：独立 $X,Y\sim\mathrm{EXP}(\lambda)$ 时，
$\min(X,Y)\sim\mathrm{EXP}(2\lambda)$（以 $t\ge0$ 的尾部概率表达）。 -/
abbrev p2_4_stmt : Prop :=
  ∀ lam : ℝ, 0 < lam →
    IsProbabilityMeasure (minLaw24 lam) ∧
      ∀ t : ℝ, 0 ≤ t →
        (minLaw24 lam).real (Set.Ici t) = Real.exp (-(2 * lam * t))

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_4
