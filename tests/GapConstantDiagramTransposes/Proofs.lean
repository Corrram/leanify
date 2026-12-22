import GapConstantDiagramTransposes.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConstantDiagramTransposes.Proofs
open GapConstantDiagramTransposes Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  exact ((CategoryTheory.Limits.constLimAdj (J := A.1) (C := C)).homEquiv A.2.2.pt A.2.1).symm_apply_apply A.2.2.π⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  exact ((CategoryTheory.Limits.colimConstAdj (J := A.1) (C := C)).homEquiv A.2.1 A.2.2.pt).apply_symm_apply A.2.2.ι⟩

end GapConstantDiagramTransposes.Proofs
