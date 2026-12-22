import GapAdditiveGroupWords.Article

namespace GapAdditiveGroupWords.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X a
  let _ := Classical.decEq X
  exact FreeAddGroup.mk_toWord⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X a
  let _ := Classical.decEq X
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X a h
  let _ := Classical.decEq X
  exact FreeAddGroup.toWord_eq_nil_iff.mpr h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X a h
  let _ := Classical.decEq X
  exact FreeAddGroup.toWord_eq_nil_iff.mp h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X Y e w
  exact (FreeGroup.freeGroupCongr e).symm_apply_apply w⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X Y e w
  exact (FreeAddGroup.freeAddGroupCongr e).symm_apply_apply w⟩

end GapAdditiveGroupWords.Proofs
