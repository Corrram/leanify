import GapHypercoverOverlapSieves.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHypercoverOverlapSieves.Proofs
open GapHypercoverOverlapSieves Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact ⟨A.k, 𝟙 _, rfl, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.E.w A.k⟩

end GapHypercoverOverlapSieves.Proofs
