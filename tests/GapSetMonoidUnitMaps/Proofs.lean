import GapSetMonoidUnitMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSetMonoidUnitMaps.Proofs
open GapSetMonoidUnitMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A
  exact monTypeEquivalenceMon.unitIso.hom_inv_id_app A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro A
  exact commMonTypeEquivalenceCommMon.unitIso.hom_inv_id_app A⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro A
  exact commGrpTypeEquivalenceCommGrpForgetCommMon.hom_inv_id_app A⟩

end GapSetMonoidUnitMaps.Proofs
