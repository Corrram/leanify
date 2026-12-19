import GapUnblockJB1014.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1014.Proofs
open GapUnblockJB1014 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (exteriorPower.pairingDual_ιMulti_ιMulti z.f z.v)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact exteriorPower.alternatingMapToDual_apply_ιMulti _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (exteriorPower.alternatingMapToDual z.R z.V z.n) _⟩

end GapUnblockJB1014.Proofs
