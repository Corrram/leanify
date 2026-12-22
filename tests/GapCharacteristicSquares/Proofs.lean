import GapCharacteristicSquares.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCharacteristicSquares.Proofs
open GapCharacteristicSquares Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact fun {_ _} f [_] => A.isPullback f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.2.2.2.2.2.fac⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact ⟨A.2.2.2.2.f_p₁,A.2.2.2.2.f_p₂⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A
  exact fun K => A.2.2.2.1.isLimit.fac K Limits.WalkingCospan.left⟩

end GapCharacteristicSquares.Proofs
