import GapUnblockJB1719.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1719.Proofs
open GapUnblockJB1719 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  exact ((HomotopicalAlgebra.FibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.Y).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  exact ((HomotopicalAlgebra.FibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.Y).inv_hom_id⟩

end GapUnblockJB1719.Proofs
