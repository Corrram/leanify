import GapUnblockJB654.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB654.Proofs
open GapUnblockJB654 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.property
  change CategoryTheory.IsIso (CategoryTheory.SimplicialObject.isoCoskOfIsCoskeletal z.val.X z.val.n).hom
  infer_instance⟩

end GapUnblockJB654.Proofs
