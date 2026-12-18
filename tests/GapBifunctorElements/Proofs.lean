import GapBifunctorElements.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBifunctorElements.Proofs
open GapBifunctorElements Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact fun _ _ f => A.2.2 f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  obtain ⟨⟨i,x⟩,h⟩ := Quot.exists_rep A.2
  exact ⟨i,x,h⟩⟩

end GapBifunctorElements.Proofs
