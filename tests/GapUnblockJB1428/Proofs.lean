import GapUnblockJB1428.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1428.Proofs
open GapUnblockJB1428 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ng
  let _ := z.ip
  let _ := z.cs
  exact congrArg (fun A : z.H →L[ℂ] z.H => ‖A z.x‖) ((VonNeumannAlgebra.mem_commutant_iff.mp z.hu) z.T z.ht)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ng
  let _ := z.ip
  let _ := z.cs
  exact (VonNeumannAlgebra.mem_commutant_iff.mp z.hu) z.T z.ht⟩

end GapUnblockJB1428.Proofs
