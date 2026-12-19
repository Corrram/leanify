import GapFunctorCurrying.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFunctorCurrying.Proofs
open GapFunctorCurrying Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  rcases A with ⟨F, G, H, t⟩
  exact congrArg (fun s => ⟨F, G, H, s⟩ : _ → JFFCQBinaryOf C) ((CategoryTheory.FunctorToTypes.functorHomEquiv F G H).apply_symm_apply t)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  rcases A with ⟨F, G, H, t⟩
  exact congrArg (fun s => ⟨F, G, H, s⟩ : _ → JFFCQCurriedOf C) ((CategoryTheory.FunctorToTypes.functorHomEquiv F G H).symm_apply_apply t)⟩

end GapFunctorCurrying.Proofs
