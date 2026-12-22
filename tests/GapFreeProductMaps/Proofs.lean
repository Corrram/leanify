import GapFreeProductMaps.Article

namespace GapFreeProductMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ N _ x
  exact congrArg (Sigma.mk x.1) (Monoid.Coprod.liftEquiv.symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ N _ x
  exact congrArg (Sigma.mk x.1) (Monoid.Coprod.liftEquiv.apply_symm_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ N _ x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ N _ x h
  exact h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro M _ N _ x
  exact congrArg (Sigma.mk x.1) (AddMonoid.Coprod.liftEquiv.symm_apply_apply x.2)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro M _ N _ x
  exact congrArg (Sigma.mk x.1) (AddMonoid.Coprod.liftEquiv.apply_symm_apply x.2)⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro M _ N _ x
  rfl⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro M _ N _ x h
  exact h⟩

end GapFreeProductMaps.Proofs
