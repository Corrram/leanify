import GapUnblockJB354.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB354.Proofs
open GapUnblockJB354 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let r := JBONBProductOf p
  let := r.norm
  let := r.inner
  let := r.dim
  let := r.size
  exact r.b.orthonormal.linearIndependent⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let r := JBONBTensorOf p
  let := r.norm
  let := r.inner
  let := r.dim
  let := r.size
  exact r.b.orthonormal.linearIndependent⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let r := JBONBExteriorOf p
  let := r.norm
  let := r.inner
  let := r.dim
  let := r.size
  exact r.b.orthonormal.linearIndependent⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  let r := JBONBCoordinatesOf p
  let := r.norm
  let := r.inner
  let := r.dim
  let := r.size
  exact r.b.orthonormal.linearIndependent⟩

end GapUnblockJB354.Proofs
