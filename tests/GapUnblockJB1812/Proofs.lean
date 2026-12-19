import GapUnblockJB1812.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1812.Proofs
open GapUnblockJB1812 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  exact congrArg z.v ((PresheafOfModulesOfCommRing.mk (R := z.R) z.F z.res z.identity z.comp).map_comp_apply z.f z.g z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.c
  exact (PresheafOfModulesOfCommRing.mk (R := z.R) z.F z.res z.identity z.comp).map_comp_apply z.f z.g z.x⟩

end GapUnblockJB1812.Proofs
