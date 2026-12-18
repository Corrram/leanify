import GapUniversalFactors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUniversalFactors.Proofs
open GapUniversalFactors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A
  let _ := A.u.p.c
  let _ := A.u.p.d
  exact ⟨A.u.U.fac A.δ, fun g h => A.u.U.postcomp_injective g _ (h.trans (A.u.U.fac A.δ).symm)⟩⟩

end GapUniversalFactors.Proofs
