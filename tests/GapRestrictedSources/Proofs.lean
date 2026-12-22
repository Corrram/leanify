import GapRestrictedSources.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedSources.Proofs
open GapRestrictedSources Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact A.2.2.2.2.2.2.2.prop⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.2.2.2.prop⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact A.2.2.property⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A
  exact fun X => (A.2.1.partialLeftAdjointHomEquiv (X := A.2.2) (Y := X)).bijective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C hC A
  exact fun X => (A.2.1.partialRightAdjointHomEquiv (X := X) (Y := A.2.2)).bijective⟩

end GapRestrictedSources.Proofs
