import GapUnderlyingMaps.Article

namespace GapUnderlyingMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X Y e
  exact e.symm.injective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X Y e
  exact e.surjective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ Y _ e
  exact ⟨e.left_inv,e.right_inv⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ Y _ e
  exact ⟨e.left_inv,e.right_inv⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ Y _ e
  exact ⟨e.left_inv,e.right_inv⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ X _ _ e
  exact e.bijective⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ X _ _ e
  exact e.symm.injective⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro R _ X _ _ e
  exact e.bijective⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro R _ X _ _ e
  exact ⟨e.left_inv,e.right_inv⟩⟩

end GapUnderlyingMaps.Proofs
