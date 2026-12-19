import GapEquivariantLieTensors.Article

namespace GapEquivariantLieTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ x
  exact TensorProduct.LieModule.liftLie_apply K L L L L x.1 _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ L _ _ x
  rfl⟩

end GapEquivariantLieTensors.Proofs
