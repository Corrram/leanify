import GapInternalHomActions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInternalHomActions.Proofs
open GapInternalHomActions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m b X Y Z f h
  have : CategoryTheory.IsIso f := h
  exact (inferInstance : CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.internalHom.map f.op).app Z))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c m b X Y Z f h
  have : CategoryTheory.IsIso f := h
  exact (inferInstance : CategoryTheory.IsIso ((CategoryTheory.MonoidalClosed.internalHom.obj (Opposite.op Z)).map f))⟩

end GapInternalHomActions.Proofs
