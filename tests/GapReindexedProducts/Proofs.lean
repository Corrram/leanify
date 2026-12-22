import GapReindexedProducts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReindexedProducts.Proofs
open GapReindexedProducts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.src
  let _ := A.tgt
  exact CategoryTheory.Limits.Pi.map'_comp_π A.r A.u⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.src
  let _ := A.tgt
  exact CategoryTheory.Limits.Sigma.ι_comp_map' A.r A.u⟩

end GapReindexedProducts.Proofs
