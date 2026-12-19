import GapUnblockJB1813.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1813.Proofs
open GapUnblockJB1813 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  exact map_add ((PresheafOfModulesOfCommRing.mk (R := z.R) z.F z.res z.identity z.comp).map z.f).hom z.x z.y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.c
  exact (PresheafOfModulesOfCommRing.mk (R := z.R) z.F z.res z.identity z.comp).map_smul z.f z.a z.x⟩

end GapUnblockJB1813.Proofs
