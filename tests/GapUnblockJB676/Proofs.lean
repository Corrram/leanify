import GapUnblockJB676.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB676.Proofs
open GapUnblockJB676 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro A _ z
  let _ := CStarAlgebra.spectralOrder (A := A)
  let _ := CStarAlgebra.spectralOrderedRing (A := A)
  exact congrArg (fun a : selfAdjoint A => (a : A)) (selfAdjoint.realPart_unitarySelfAddISMul z.a z.h)⟩

end GapUnblockJB676.Proofs
