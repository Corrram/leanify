import GapUnblockJB731.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB731.Proofs
open GapUnblockJB731 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact z.b.toBasis.addHaar_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.b.measurePreserving_measurableEquiv⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin z.n)) = z.n) := ⟨by simp⟩
  exact z.w.measure_parallelepiped z.b.toBasis⟩

end GapUnblockJB731.Proofs
