import GapUnblockJB986.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB986.Proofs
open GapUnblockJB986 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact congrArg (fun T : E →L[ℝ] E => T z.v) (Bundle.Pretrivialization.continuousLinearMapCoordChange_apply (RingHom.id ℝ) (z.Z.localTriv z.i) (z.Z.localTriv z.j) (z.Z.localTriv z.i) (z.Z.localTriv z.j) z.b ⟨⟨z.hi,z.hi⟩,⟨z.hj,z.hj⟩⟩ z.L)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ⟨z.hi,z.hj⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact ⟨⟨z.hi,z.hi⟩,⟨z.hj,z.hj⟩⟩⟩

end GapUnblockJB986.Proofs
