import GapPairedDiagrams.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPairedDiagrams.Proofs
open GapPairedDiagrams Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  have hF : CategoryTheory.Limits.HasLimit A.F := h.1.1
  have hG : CategoryTheory.Limits.HasLimit A.G := h.1.2
  have hT : CategoryTheory.Limits.PreservesLimit₂ A.F A.G A.T := h.2
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  have hF : CategoryTheory.Limits.HasColimit A.F := h.1.1
  have hG : CategoryTheory.Limits.HasColimit A.G := h.1.2
  have hT : CategoryTheory.Limits.PreservesColimit₂ A.F A.G A.T := h.2
  infer_instance⟩

end GapPairedDiagrams.Proofs
