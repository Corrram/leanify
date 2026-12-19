import GapUnblockJB1556.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1556.Proofs
open GapUnblockJB1556 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.ad
  let e := alexDiscEquivPreord.unitIso.app (AlexDisc.of E)
  exact CategoryTheory.ConcreteCategory.congr_hom e.hom_inv_id z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.ad
  let e := alexDiscEquivPreord.unitIso.app (AlexDisc.of E)
  exact CategoryTheory.ConcreteCategory.congr_hom e.hom_inv_id z.y⟩

end GapUnblockJB1556.Proofs
