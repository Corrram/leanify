import GapUnblockJB703.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB703.Proofs
open GapUnblockJB703 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  let _ := z.ring
  let _ := z.alg
  exact z.h.lift_eq z.f z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  let _ := z.inv
  let _ := z.ring
  let _ := z.alg
  exact CliffordAlgebra.toBaseChange_ofBaseChange z.A z.Q z.x⟩

end GapUnblockJB703.Proofs
