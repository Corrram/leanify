import GapParametrizedTransposes.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapParametrizedTransposes.Proofs
open GapParametrizedTransposes Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact (S.a.homEquiv (X₁ := S.i) (X₂ := S.X) (X₃ := S.Y)).symm_apply_apply S.f⟩

end GapParametrizedTransposes.Proofs
