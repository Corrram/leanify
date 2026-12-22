import GapLocalizationComparisonEquivalences.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizationComparisonEquivalences.Proofs
open GapLocalizationComparisonEquivalences Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.a
  let _ := A.b
  exact CategoryTheory.Localization.uniq_symm A.F A.G A.W⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.a
  let _ := A.b
  exact ⟨CategoryTheory.Localization.compUniqFunctor A.F A.G A.W⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  let _ := A.a
  let _ := A.b
  exact ⟨CategoryTheory.Localization.compUniqInverse A.F A.G A.W⟩⟩

end GapLocalizationComparisonEquivalences.Proofs
