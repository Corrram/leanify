import GapOrderedMapData.Article

namespace GapOrderedMapData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ _ _ Y _ _ _ f
  exact map_one f.toMonoidHom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ _ _ Y _ _ _ f
  exact map_zero f.toAddMonoidHom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ Y _ f
  exact map_zero f.toMonoidWithZeroHom⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ _ Y _ _ f
  exact map_one f.toMonoidHom⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ _ Y _ _ f
  exact map_one f.toMulEquiv⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X _ c
  exact c.toSubmonoid.one_mem⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X _ c
  exact c.toAddSubmonoid.zero_mem⟩

end GapOrderedMapData.Proofs
