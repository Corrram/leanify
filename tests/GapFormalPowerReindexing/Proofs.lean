import GapFormalPowerReindexing.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFormalPowerReindexing.Proofs
open GapFormalPowerReindexing Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  exact Limits.FormalCoproduct.mapPower_powerMap S.f S.g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  let := S.a
  let := S.b
  exact Limits.FormalCoproduct.mapPower_π S.U S.g S.i⟩

end GapFormalPowerReindexing.Proofs
