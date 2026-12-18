import GapUnitProjections.Article

namespace GapUnitProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ u a b ⟨rfl,rfl⟩
  exact u.val_inv⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ u
  exact ⟨-u,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D _ G _ x
  exact congrArg RegularWreathProduct.left (inv_inv x)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ f
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ X _ _ f
  let _ := f.2.1
  let _ := f.2.2.1
  exact f.2.2.2.symm.bijective⟩

end GapUnitProjections.Proofs
