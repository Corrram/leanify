import GapUnblockJB1903.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1903.Proofs
open GapUnblockJB1903 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (Homeomorph.sumComm E E).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact (Homeomorph.sumAssoc E E E).symm_apply_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  exact (Homeomorph.sumSumSumComm E E E E).symm_apply_apply _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ z
  exact (Homeomorph.emptySum E Empty).symm_apply_apply _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro E _ z
  exact (Homeomorph.sumEmpty E Empty).symm_apply_apply _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro E _ z
  exact (Homeomorph.sumCongr z.f z.f).symm_apply_apply _⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro E _ z
  exact (Homeomorph.sumPiEquivProdPi E E (fun _ => E)).symm_apply_apply _⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro E _ z
  exact (Homeomorph.sumArrowHomeomorphProdArrow (X := E) (ι := E) (ι' := E)).symm_apply_apply _⟩

end GapUnblockJB1903.Proofs
