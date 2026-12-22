import GapUnblockJB496.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB496.Proofs
open GapUnblockJB496 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ p
  exact (AlgebraicTopology.DoldKan.toKaroubiCompN₂IsoN₁.app p).isIso_hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ p
  rfl⟩

end GapUnblockJB496.Proofs
