import GapUnblockJB1064.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1064.Proofs
open GapUnblockJB1064 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact TopCat.Presheaf.presieveOfCovering.indexOfHom_spec z.B (TopCat.Presheaf.presieveOfCovering.homOfIndex z.B z.i)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact TopCat.Presheaf.presieveOfCovering.mem_grothendieckTopology z.B⟩

end GapUnblockJB1064.Proofs
