import GapFiberProperties.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFiberProperties.Proofs
open GapFiberProperties Leanify.Types CategoryTheory

theorem realizedFiber {C : Type} [Leanify.Types.SmallBicategory C] {P : JFIDFamilyOf C}
    (M : JFIDSelectedOf C) (h : JFIDSelectedForOf P M) : JFIDWitnessOf (JFIDFiberOf M) P := by
  rw [← show M.1 = P from h]
  exact ⟨M.2.2.1,M.2.2.2⟩
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h _ e
  rw [e]
  exact realizedFiber _ h⟩

end GapFiberProperties.Proofs
