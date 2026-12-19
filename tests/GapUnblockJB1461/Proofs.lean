import GapUnblockJB1461.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1461.Proofs
open GapUnblockJB1461 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.cs
  exact (kuratowskiEmbedding.isometry E).dist_eq _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.cs
  let _ : Nonempty E := ⟨z.x⟩
  exact ⟨z.x, rfl⟩⟩

end GapUnblockJB1461.Proofs
