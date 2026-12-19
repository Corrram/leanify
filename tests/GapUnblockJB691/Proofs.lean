import GapUnblockJB691.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB691.Proofs
open GapUnblockJB691 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.epi
  exact CompHaus.lift_lifts (Z := z.Z) z.e z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.epi
  exact Profinite.lift_lifts (Z := z.Z) z.e z.f⟩

end GapUnblockJB691.Proofs
