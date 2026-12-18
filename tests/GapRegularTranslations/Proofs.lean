import GapRegularTranslations.Article

namespace GapRegularTranslations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ f
  exact (letI : Mul (MulActionHom (_root_.id : M → M) M M) := ⟨fun f g => f.comp g⟩; MulActionHom.End.equivMulOpposite (M := M) |>.toEquiv).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro M _ f h
  rw [show f = MulActionHom.id (M) from h]
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ f
  exact (letI : Mul (MulActionHom (_root_.id : MulOpposite M → MulOpposite M) M M) := ⟨fun f g => f.comp g⟩; MulActionHom.End.mulOppositeEquiv (M := M) |>.toEquiv).symm_apply_apply f⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro M _ f h
  rw [show f = MulActionHom.id (MulOpposite M) from h]
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro M _ f
  exact (letI : Add (AddActionHom (_root_.id : M → M) M M) := ⟨fun f g => f.comp g⟩; AddActionHom.End.equivAddOpposite (M := M) |>.toEquiv).symm_apply_apply f⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro M _ f h
  rw [show f = AddActionHom.id (M) from h]
  rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro M _ f
  exact (letI : Add (AddActionHom (_root_.id : AddOpposite M → AddOpposite M) M M) := ⟨fun f g => f.comp g⟩; AddActionHom.End.addOppositeEquiv (M := M) |>.toEquiv).symm_apply_apply f⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro M _ f h
  rw [show f = AddActionHom.id (AddOpposite M) from h]
  rfl⟩

end GapRegularTranslations.Proofs
