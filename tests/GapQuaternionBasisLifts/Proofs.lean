import GapQuaternionBasisLifts.Article

namespace GapQuaternionBasisLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x
  exact congrArg (fun z => (⟨x.1,x.2.1,x.2.2.1,z⟩ : QuaternionBasisData R A)) (QuaternionAlgebra.lift.symm_apply_apply x.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x z _
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ x z _
  rfl⟩

end GapQuaternionBasisLifts.Proofs
