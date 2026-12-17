import GapDiagramSections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiagramSections.Proofs
open GapDiagramSections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i S i
  exact S.2.2.fst_eq_snd i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i E
  let _ := E.succ
  let _ := E.bot
  exact E.t.map_zero⟩

end GapDiagramSections.Proofs
