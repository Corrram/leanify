import GapComparisonTuples.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapComparisonTuples.Proofs
open GapComparisonTuples Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i A x h
  exact (ConcreteCategory.congr_hom (Equalizer.Sieve.w A.1 A.2.2.1) x).symm.trans h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i A x h
  let _ := A.2.2.2.1.down
  exact (ConcreteCategory.congr_hom (Equalizer.Presieve.w A.1 A.2.2.1) x).symm.trans h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i A x h
  let _ := A.2.2.2.2.2.1.down
  exact (ConcreteCategory.congr_hom (Equalizer.Presieve.Arrows.w A.1 A.2.2.1 A.2.2.2.2.1) x).symm.trans h⟩

end GapComparisonTuples.Proofs
