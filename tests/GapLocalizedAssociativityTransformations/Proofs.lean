import GapLocalizedAssociativityTransformations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizedAssociativityTransformations.Proofs
open GapLocalizedAssociativityTransformations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.h
  let := S.i
  let := S.j
  let := S.k
  let := S.t
  let := S.x
  let := S.y
  let := S.z
  let := S.r
  let := S.o
  let := S.p
  let := S.q
  let := S.a
  let := S.b
  let := S.s
  let := S.μ
  let := S.ν
  let := S.ξ
  let := S.ρ
  exact (Localization.associator S.L S.M S.N S.𝒜 S.ℬ S.𝒟 S.W S.V S.U S.W₁ S.W₂ S.α S.F₁' S.G' S.F' S.G₂').hom_inv_id⟩

end GapLocalizedAssociativityTransformations.Proofs
