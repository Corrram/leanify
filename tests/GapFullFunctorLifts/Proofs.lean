import GapFullFunctorLifts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFullFunctorLifts.Proofs
open GapFullFunctorLifts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  let _ := A.full
  exact A.F.map_preimage A.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  let _ := A.full
  have t : A.F.Faithful := h
  exact ⟨A.F.preimage A.f, A.F.map_preimage A.f, fun g hg => A.F.map_injective (hg.trans (A.F.map_preimage A.f).symm)⟩⟩

end GapFullFunctorLifts.Proofs
