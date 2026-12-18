import GapRefinementArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRefinementArrows.Proofs
open GapRefinementArrows Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact A.2.2.2.2.2.fac⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.2.2.2.2.w₀⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC h A
  exact A.2.2.2.property⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i H h T j
  exact H.2.fac T j⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intros
  rename_i P h j
  exact P.2.2.w j.2⟩

end GapRefinementArrows.Proofs
