import GapUncurriedUniversalCones.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUncurriedUniversalCones.Proofs
open GapUncurriedUniversalCones Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact (CategoryTheory.Limits.coneOfConeUncurryIsLimit (D := A.D) A.h A.p).lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact (CategoryTheory.Limits.coconeOfCoconeUncurryIsColimit (D := A.D) A.h A.p).desc_self⟩

end GapUncurriedUniversalCones.Proofs
