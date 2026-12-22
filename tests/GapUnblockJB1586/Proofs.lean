import GapUnblockJB1586.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1586.Proofs
open GapUnblockJB1586 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.r (TopCat.Presheaf.stalkFunctor_map_germ_apply z.U z.x z.hx z.f z.s)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply z.U z.x z.hx z.f z.s⟩

end GapUnblockJB1586.Proofs
