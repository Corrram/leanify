import GapUnblockJB232.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB232.Proofs
open GapUnblockJB232 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro ⟨X,Y,i,h⟩
  cases h
  exact inferInstance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro r
  exact CategoryTheory.Quotient.sound _ r.rel⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f
  let := f.h
  exact Quotient.exists_rep f.f⟩

end GapUnblockJB232.Proofs
