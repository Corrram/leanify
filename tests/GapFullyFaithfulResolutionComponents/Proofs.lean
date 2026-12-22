import GapFullyFaithfulResolutionComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFullyFaithfulResolutionComponents.Proofs
open GapFullyFaithfulResolutionComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.a
  let := S.h
  let := S.k
  exact LocalizerMorphism.functorialRightResolutions.Φ_functor_map_ι_app (Φ := S.P) (i := S.u) S.X⟩

end GapFullyFaithfulResolutionComponents.Proofs
