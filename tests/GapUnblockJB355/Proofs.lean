import GapUnblockJB355.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB355.Proofs
open GapUnblockJB355 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let r := JBGSchmidtOrthoOf p
  let := r.norm
  let := r.inner
  let := r.dim
  exact r.b.linearIndependent⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let r := JBGSchmidtONBOf p
  let := r.norm
  let := r.inner
  let := r.dim
  let := r.size
  exact r.b.toBasis.span_eq⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let r := JBUnitLineBasisOf p
  let := r.norm
  let := r.inner
  let := r.dim
  exact r.b.linearIndependent⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  let r := JBUnitLineONBOf p
  let := r.norm
  let := r.inner
  let := r.dim
  let := r.size
  exact r.b.orthonormal.linearIndependent⟩

end GapUnblockJB355.Proofs
