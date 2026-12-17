import GapDiscreteArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiscreteArrows.Proofs
open GapDiscreteArrows Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i f
  exact f.2.2.eq⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i A
  exact A.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro A
  rfl⟩

end GapDiscreteArrows.Proofs
