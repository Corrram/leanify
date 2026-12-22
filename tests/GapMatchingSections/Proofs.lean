import GapMatchingSections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMatchingSections.Proofs
open GapMatchingSections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i F i
  exact ⟨F.2.2.2.2.2.inj i⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C inst conc F
  exact F.2.2.2.2.2.2⟩

end GapMatchingSections.Proofs
