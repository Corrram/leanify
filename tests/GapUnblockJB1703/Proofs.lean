import GapUnblockJB1703.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1703.Proofs
open GapUnblockJB1703 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact ⟨z.s, z.hs, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact Finset.image_nonempty.mpr (z.K.isRelLowerSet_faces z.hs).1⟩

end GapUnblockJB1703.Proofs
