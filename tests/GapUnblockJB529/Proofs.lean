import GapUnblockJB529.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB529.Proofs
open GapUnblockJB529 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact TopologicalSpace.Opens.functor_obj_map_obj p.hf⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact p.hf.functor_obj_injective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact ⟨p.hf.isOpenMap.adjunction⟩⟩

end GapUnblockJB529.Proofs
