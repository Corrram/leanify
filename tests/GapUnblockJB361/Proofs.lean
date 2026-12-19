import GapUnblockJB361.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB361.Proofs
open GapUnblockJB361 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  classical
  let := p.2.1
  exact congrArg (fun e => JBPackageLinearIso (X := TensorProduct K (Module.Dual K p.1.1) p.1.2) (Y := p.1.1 →ₗ[K] p.1.2) e) (dualTensorHomEquivOfBasis_eq_dualTensorHomEquiv (N := p.1.2) (Module.finBasis K p.1.1))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact (JBTensorTwoHomOf p).2.2.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  exact (JBTensorLeftHomOf p).2.2.bijective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ p
  exact (JBTensorRightHomOf p).2.2.bijective⟩

end GapUnblockJB361.Proofs
