import GapUnblockJB716.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB716.Proofs
open GapUnblockJB716 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  let _ := z.h
  exact congrArg (fun I : Submodule R R => (I : Set R)) (Submodule.IsPrincipal.span_singleton_generator z.I)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  exact LinearMap.comap_leq_ker_subToSupQuotient z.I z.J⟩

end GapUnblockJB716.Proofs
