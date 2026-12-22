import GapCyclicChoices.Article

namespace GapCyclicChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X m a b c h
  exact m.btw_cyclic_left h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X m a b c h k
  exact (m.sbtw_iff_btw_not_btw.mp h).2 (m.sbtw_iff_btw_not_btw.mp k).1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X m a b c h
  exact m.btw_cyclic_left h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X m a b c h k
  exact (m.sbtw_iff_btw_not_btw.mp h).2 (m.sbtw_iff_btw_not_btw.mp k).1⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X m a b c h
  exact m.btw_cyclic_left h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X m a b c h k
  exact (m.sbtw_iff_btw_not_btw.mp h).2 (m.sbtw_iff_btw_not_btw.mp k).1⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X m a b c
  exact m.self_distrib⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X m a
  exact m.fix⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro X m a b c
  exact m.self_distrib⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro X m a b c
  exact m.self_distrib⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro X _ m
  let _ := m
  exact bot_le⟩

end GapCyclicChoices.Proofs
