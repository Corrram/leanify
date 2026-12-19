import GapUnblockJB988.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB988.Proofs
open GapUnblockJB988 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact congrArg (fun T : E [⋀^Fin 2]→L[ℝ] E => T z.v) (Bundle.Pretrivialization.continuousAlternatingMapCoordChange_apply (𝕜 := ℝ) (ι := Fin 2) (e₁ := z.Z.localTriv z.i) (e₁' := z.Z.localTriv z.j) (e₂ := z.Z.localTriv z.i) (e₂' := z.Z.localTriv z.j) z.b ⟨⟨z.hi,z.hi⟩,⟨z.hj,z.hj⟩⟩ z.L)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ⟨z.hi,z.hj⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact ⟨⟨z.hi,z.hi⟩,⟨z.hj,z.hj⟩⟩⟩

end GapUnblockJB988.Proofs
