import GapFreeYonedaEvaluation.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFreeYonedaEvaluation.Proofs
open GapFreeYonedaEvaluation Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  rcases A with ⟨S, f⟩
  let _ := S.col
  exact congrArg (fun g => (⟨S, g⟩ : Leanify.Types.JFFYevQTransformationOf C)) ((CategoryTheory.Presheaf.freeYonedaHomEquiv (X := S.X) (M := S.M) (F := S.F)).left_inv f)⟩

end GapFreeYonedaEvaluation.Proofs
