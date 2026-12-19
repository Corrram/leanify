import GapUnblockJB1207.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1207.Proofs
open GapUnblockJB1207 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ _ z
  exact (z.h.stieltjesFunctionRightLim z.a).mono z.le⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ _ z
  exact (z.h.stieltjesFunctionRightLim z.a).right_continuous z.b⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ _ z
  exact (z.h.stieltjesFunctionRightLim z.a).measure_Ioc _ _⟩

end GapUnblockJB1207.Proofs
