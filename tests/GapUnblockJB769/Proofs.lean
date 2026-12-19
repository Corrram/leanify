import GapUnblockJB769.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB769.Proofs
open GapUnblockJB769 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.h
  exact AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.lift_fac z.f z.g z.hr⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.h
  exact AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.lift_fac z.f z.g z.hr⟩

end GapUnblockJB769.Proofs
