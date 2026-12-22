import GapUnblockJB124.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB124.Proofs
open GapUnblockJB124 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  exact f.2.2.hom.continuous⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  exact f.2.2.base.hom.continuous⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f
  exact f.2.2.toHom.base.hom.continuous⟩

end GapUnblockJB124.Proofs
