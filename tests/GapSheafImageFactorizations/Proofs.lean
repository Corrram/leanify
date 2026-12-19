import GapSheafImageFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafImageFactorizations.Proofs
open GapSheafImageFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact Sheaf.toImage_ι S.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  exact (inferInstance : Epi (Sheaf.toImage S.f))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC S
  exact (inferInstance : Mono (Sheaf.imageι S.f))⟩

end GapSheafImageFactorizations.Proofs
