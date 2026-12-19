import GapUnblockJB525.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB525.Proofs
open GapUnblockJB525 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p J h
  exact ⟨p.π.biUnionIndex_mem h,p.π.mem_biUnionIndex h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact p.π.biUnion_le p.f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact BoxIntegral.Prepartition.iUnion_compl _⟩

end GapUnblockJB525.Proofs
