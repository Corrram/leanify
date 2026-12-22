import GapUnblockJB1079.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1079.Proofs
open GapUnblockJB1079 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact z.h.isCoskeletal⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (CategoryTheory.Nerve.cosk₂Iso.app z.C).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (CategoryTheory.Nerve.cosk₂Iso.app z.C).inv_hom_id⟩

end GapUnblockJB1079.Proofs
