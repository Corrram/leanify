import GapUnblockJB1557.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1557.Proofs
open GapUnblockJB1557 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.ad
  let e := alexDiscEquivPreord.unitIso.app (AlexDisc.of E)
  have hx : e.inv (e.hom z.x) = z.x := CategoryTheory.ConcreteCategory.congr_hom e.hom_inv_id z.x
  have hy : e.inv (e.hom z.y) = z.y := CategoryTheory.ConcreteCategory.congr_hom e.hom_inv_id z.y
  exact fun h => hx.symm.trans ((congrArg (fun x => e.inv x) h).trans hy)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.ad
  let e := alexDiscEquivPreord.unitIso.app (AlexDisc.of E)
  exact e.hom_inv_id⟩

end GapUnblockJB1557.Proofs
