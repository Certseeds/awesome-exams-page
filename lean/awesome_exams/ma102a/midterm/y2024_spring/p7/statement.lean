module

public import awesome_exams.ma102a.midterm.y2024_spring.p7.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p7

@[expose] public section

/-!
# MA102a 2024 春 期中 第七题命题

参考答案核对：
1. 参考答案保留了参数 $a$（并未默认 $a=1$），最终矩阵为
   - $(1,1)$：$a\cos u(\sin v+\cos v)-a\sin u$；
   - $(1,2)$：$a\sin u(\cos v-\sin v)$；
   - $(2,1)$：$a^{3}\sin u\sin v\cos v(2\cos^{2}u-\sin^{2}u)$；
   - $(2,2)$：$a^{3}\sin^{2}u\cos u(\cos^{2}v-\sin^{2}v)$。
2. 参考答案矩阵中“$\partial f_3/\partial z$”笔误按 NOTE 应为 $\partial f_2/\partial z$，
   对应 $Jf$ 第二行 $(yz,xz,xy)$。
3. `jacobiH` 的第二行两个表达式即未化简偏导
   $yz(a\cos u\cos v)+xz(a\cos u\sin v)-xy(a\sin u)$ 与
   $-yz(a\sin u\sin v)+xz(a\sin u\cos v)$（其中 $x,y,z$ 取自 $g(u,v)$）经三角恒等式化简的结果。
-/

/-- 第七题：对任意参数 $a$ 与 $(u,v)$，链式法则给出 $Jf(g(u,v))\cdot Jg(u,v)=J(f\circ g)$，
且复合映射四个偏导（对 $u,v$ 的切片导数）均存在并等于 `jacobiH` 的对应元素。 -/
abbrev p7_stmt : Prop :=
  ∀ a u v : ℝ,
    Jf (g0 a (u, v)) * Jg a u v = jacobiH a u v ∧
    HasDerivAt (fun u' => (h a (u', v)).1) (jacobiH a u v 0 0) u ∧
    HasDerivAt (fun v' => (h a (u, v')).1) (jacobiH a u v 0 1) v ∧
    HasDerivAt (fun u' => (h a (u', v)).2) (jacobiH a u v 1 0) u ∧
    HasDerivAt (fun v' => (h a (u, v')).2) (jacobiH a u v 1 1) v

end

end awesome_exams.ma102a.midterm.y2024_spring.p7
