import GapKernelSubobjectLifts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapKernelSubobjectLifts.Proofs
open GapKernelSubobjectLifts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  let := S.a
  exact CategoryTheory.Limits.factorThruKernelSubobject_comp_arrow S.f S.g S.h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S
  let := S.a
  exact CategoryTheory.Limits.factorThruKernelSubobject_comp_kernelSubobjectIso S.f S.g S.h⟩

end GapKernelSubobjectLifts.Proofs
