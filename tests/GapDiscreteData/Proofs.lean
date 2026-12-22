import GapDiscreteData.Article

namespace GapDiscreteData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X p _ rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X p _ rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X s
  exact Nat.cast_pos.mpr (FreeAddMagma.length_pos s)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X m A E hE h x hx
  exact (hE x).mpr (m.subset_ground A h hx)⟩

end GapDiscreteData.Proofs
