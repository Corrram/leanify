import GapLatticeProjections.Article

namespace GapLatticeProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ S a b ha hb
  exact S.inf_mem ha hb⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ S
  exact ⟨⊤, S.top_mem⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ I
  exact I.nonempty'⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ S h
  exact h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ _ Y _ _ f s hs
  have he := funext hs
  subst s
  exact OrderHomClass.mono f⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X _ _ Y _ _ f
  exact OrderHomClass.mono f⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X _ _ Y _ _ f
  exact OrderHomClass.mono f⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X _ _ Y _ _ f
  exact OrderHomClass.mono f⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro X _ Y _ f
  exact OrderHomClass.mono f⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro X _ Y _ f
  exact OrderHomClass.mono f⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro X _ Y _ f
  exact OrderHomClass.mono f⟩

end GapLatticeProjections.Proofs
