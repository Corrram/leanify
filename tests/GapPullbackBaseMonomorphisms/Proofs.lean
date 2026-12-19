import GapPullbackBaseMonomorphisms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPullbackBaseMonomorphisms.Proofs
open GapPullbackBaseMonomorphisms Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.h
  let := S.m
  exact CategoryTheory.Limits.pullback_map_eq_pullbackFstFstIso_inv S.f S.g S.a S.b S.i S.j S.k S.p S.q⟩

end GapPullbackBaseMonomorphisms.Proofs
