import GapUnblockJB1718.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1718.Proofs
open GapUnblockJB1718 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  exact congrArg z.v ((HomotopicalAlgebra.CofibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.X).inv_hom_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  exact ((HomotopicalAlgebra.CofibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.X).hom_inv_id⟩

end GapUnblockJB1718.Proofs
