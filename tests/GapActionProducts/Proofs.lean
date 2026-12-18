import GapActionProducts.Article

namespace GapActionProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro G _ X _ _ f g p rfl
  apply MulActionHom.ext
  intro x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro G _ X _ _ f g p rfl
  apply MulActionHom.ext
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro G _ X _ _ f p rfl y
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro G _ X _ f g p rfl
  apply AddActionHom.ext
  intro x
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro G _ X _ f g p rfl
  apply AddActionHom.ext
  intro x
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro G _ X _ f p rfl y
  rfl⟩

end GapActionProducts.Proofs
