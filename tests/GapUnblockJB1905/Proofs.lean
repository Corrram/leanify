import GapUnblockJB1905.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1905.Proofs
open GapUnblockJB1905 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (MeasurableEquiv.sumCongr z.f z.f).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact (MeasurableEquiv.prodSumDistrib E E E).symm_apply_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  exact (MeasurableEquiv.sumProdDistrib E E E).symm_apply_apply _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ z
  exact (MeasurableEquiv.sumProdSum E E E E).symm_apply_apply _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro E _ z
  exact (MeasurableEquiv.sumPiEquivProdPi (fun _ : E ⊕ E => E)).symm_apply_apply _⟩

end GapUnblockJB1905.Proofs
