import GapUnblockJB1641.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1641.Proofs
open GapUnblockJB1641 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.tb
  let _ := z.tf
  exact ((Bundle.Trivialization.sourceHomeomorphBaseSetProd_symm_apply.aux z.e) (⟨z.x.val, z.h z.x.property⟩, z.f)).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.tb
  let _ := z.tf
  exact (z.e.preimageHomeomorph z.h).apply_symm_apply _⟩

end GapUnblockJB1641.Proofs
