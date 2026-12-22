import GapGrothendieckKernelCoconeLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGrothendieckKernelCoconeLegs.Proofs
open GapGrothendieckKernelCoconeLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.a
  let := S.h
  let := S.j
  exact IsGrothendieckAbelian.IsPresentable.injectivity₀.hf (Y := S.Y) (j₀ := S.i) S.z S.k⟩

end GapGrothendieckKernelCoconeLegs.Proofs
