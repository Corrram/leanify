import GapUnblockJB711.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB711.Proofs
open GapUnblockJB711 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  exact MultilinearMap.fromDirectSumEquiv_lof (R := R) (M' := R) (M := fun _ : Fin z.n => fun _ : Fin z.k => R) z.f z.p z.x⟩

end GapUnblockJB711.Proofs
