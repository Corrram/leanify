import GapGradeChoices.Article

namespace GapGradeChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ m
  exact m.le_succ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ m
  exact m.pred_le⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ _ _ _ m
  exact m.le_succ⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ _ _ _ m
  exact m.pred_le⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro I _ X _ m
  exact m.grade_strictMono⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro I _ X _ m
  exact m.grade_strictMono⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro I _ X _ m
  exact m.grade_strictMono⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro I _ X _ m
  exact m.grade_strictMono⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro X _ m a
  exact ⟨a,(m.finset_mem_Icc a a a).mpr ⟨le_refl a,le_refl a⟩⟩⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro X _ m a
  exact ⟨a,(m.finset_mem_Ici a a).mpr (le_refl a)⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro X _ m a
  exact ⟨a,(m.finset_mem_Iic a a).mpr (le_refl a)⟩⟩

end GapGradeChoices.Proofs
