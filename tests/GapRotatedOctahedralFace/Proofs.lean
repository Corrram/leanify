import GapRotatedOctahedralFace.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRotatedOctahedralFace.Proofs
open GapRotatedOctahedralFace Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.z
  let := S.s
  let := S.b
  let := S.p
  exact S.t.comm₁⟩

end GapRotatedOctahedralFace.Proofs
