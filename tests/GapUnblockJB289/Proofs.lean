import GapUnblockJB289.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB289.Proofs
open GapUnblockJB289 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ D
  exact D.packingRadius_pos⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ D
  exact D.coveringRadius_pos⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ D
  exact D.isSeparated_packingRadius⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ D
  exact ⟨D,rfl⟩⟩

end GapUnblockJB289.Proofs
