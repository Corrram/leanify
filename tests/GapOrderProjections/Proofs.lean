import GapOrderProjections.Article

namespace GapOrderProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ Y _ f s hs
  have he := funext hs
  subst s
  exact OrderHomClass.mono f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ Y _ f
  exact f.2.gc'.monotone_l⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ Y _ f
  exact OrderHomClass.mono f⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ Y _ f
  exact OrderHomClass.mono f⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ Y _ f
  exact OrderHomClass.mono f⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X _ Y _ f
  exact OrderHomClass.mono f⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X _ u
  exact ⟨u,rfl⟩⟩

end GapOrderProjections.Proofs
