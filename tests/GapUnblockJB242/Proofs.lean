import GapUnblockJB242.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB242.Proofs
open GapUnblockJB242 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro B _ x
  rcases x with @⟨A,inst,f,z⟩
  change Option (MonoidWithZeroHom.valueMonoid f) at z
  cases z with
  | none => exact ⟨0,map_zero f⟩
  | some a => exact a.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ _ x
  rfl⟩

end GapUnblockJB242.Proofs
