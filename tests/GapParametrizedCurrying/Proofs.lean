import GapParametrizedCurrying.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapParametrizedCurrying.Proofs
open GapParametrizedCurrying Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c D d F G H _
  rcases H with ⟨U, V, A, t⟩
  exact congrArg (fun s => ⟨U, V, A, s⟩ : _ → JFEnParamOf C D) ((CategoryTheory.Functor.functorHomEquiv U V A).apply_symm_apply t)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c D d F G H _
  rcases H with ⟨U, V, A, t⟩
  exact congrArg (fun s => ⟨U, V, A, s⟩ : _ → JFPXQArrowOf C D) ((CategoryTheory.Functor.functorHomEquiv U V A).symm_apply_apply t)⟩

end GapParametrizedCurrying.Proofs
