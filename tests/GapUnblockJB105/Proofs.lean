import GapUnblockJB105.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB105.Proofs
open GapUnblockJB105 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro p f rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p H _
  exact congrArg (fun x => (⟨H.1,x⟩ : Leanify.Types.JBRelativeClassOf)) H.2.2.2.eq⟩

end GapUnblockJB105.Proofs
