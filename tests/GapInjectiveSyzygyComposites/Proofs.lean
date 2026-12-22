import GapInjectiveSyzygyComposites.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInjectiveSyzygyComposites.Proofs
open GapInjectiveSyzygyComposites Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.z
  let := S.h
  let := S.c
  change S.f ≫ Limits.cokernel.π S.f ≫ Injective.ι (Limits.cokernel S.f) = 0
  simp⟩

end GapInjectiveSyzygyComposites.Proofs
