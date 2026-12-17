import GapUnblockJB197.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB197.Proofs
open GapUnblockJB197 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact bot_le⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact le_top⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let := p.cat
  let := p.fil
  exact CategoryTheory.Limits.Types.jointly_surjective_of_isColimit p.h p.x⟩

end GapUnblockJB197.Proofs
