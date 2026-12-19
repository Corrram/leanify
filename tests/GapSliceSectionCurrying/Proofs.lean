import GapSliceSectionCurrying.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSliceSectionCurrying.Proofs
open GapSliceSectionCurrying Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h A
  rcases A with ⟨S,u⟩
  let _ := S.closed
  let _ := S.pb
  let _ := S.br
  exact congrArg (fun v => (⟨S,v⟩ : Leanify.Types.JFSlSCQSectionOf C)) (CategoryTheory.Over.sectionsUncurry_sectionsCurry (u := u))⟩

end GapSliceSectionCurrying.Proofs
