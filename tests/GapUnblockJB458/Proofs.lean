import GapUnblockJB458.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB458.Proofs
open GapUnblockJB458 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact p.fine.biUnionPrepartition (fun J => (p.f J).toPrepartition)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact BoxIntegral.TaggedPrepartition.isSubordinate_biUnionTagged.mpr p.localFine⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  rfl⟩

end GapUnblockJB458.Proofs
