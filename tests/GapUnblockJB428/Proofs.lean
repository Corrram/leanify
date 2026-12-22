import GapUnblockJB428.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB428.Proofs
open GapUnblockJB428 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ _ p
  rw [Complex.map_isometryOfOrthonormal]
  simp [Complex.isometryOfOrthonormal]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ _ p
  exact Complex.map_isometryOfOrthonormal p.1 p.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ _ p
  exact (JBPlaneIdentificationOf p).surjective⟩

end GapUnblockJB428.Proofs
