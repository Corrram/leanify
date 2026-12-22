import GapUnblockJB148.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB148.Proofs
open GapUnblockJB148 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X U
  exact @CompletelyRegularSpace.of_exists_uniformSpace X U.toTopologicalSpace ⟨UniformSpace.ofCore U, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X U
  exact U.nhds_toTopologicalSpace⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X x
  exact fun _ h => x.1.2 (funext h)⟩

end GapUnblockJB148.Proofs
