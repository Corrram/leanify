import GapLocalizationCriteria.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizationCriteria.Proofs
open GapLocalizationCriteria Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro A B C D S h
  let _ : S.2.2.IsLocalizedEquivalence := h
  show S.2.2.op.IsLocalizedEquivalence
  infer_instance⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro A B C D S h
  let _ : S.2.2.IsLocalizedEquivalence := h
  exact h.isEquivalence⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro A B C D S h
  let _ : S.2.2.IsLocalizedFullyFaithful := h
  show S.2.2.op.IsLocalizedFullyFaithful
  infer_instance⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro A B C D S h
  let _ : S.2.2.IsLocalizedFullyFaithful := h
  exact h.nonempty_fullyFaithful⟩

end GapLocalizationCriteria.Proofs
