import GapSubmonoidFunctors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSubmonoidFunctors.Proofs
open GapSubmonoidFunctors Leanify.Types CategoryTheory

theorem submonoidAntisymm {C : Type} [Leanify.Types.SmallCategory C]
    {S T : JFFnSubmonoidOf C} (h : JFFnSubmonoidIncOf T S ∧ JFFnSubmonoidIncOf S T) :
    S = T := by
  obtain ⟨F,S⟩ := S
  obtain ⟨G,T⟩ := T
  obtain ⟨⟨he,h⟩,⟨_,k⟩⟩ := h
  change F = G at he
  subst G
  rw [le_antisymm (show S ≤ T from h) (show T ≤ S from k)]
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact submonoidAntisymm h⟩

end GapSubmonoidFunctors.Proofs
