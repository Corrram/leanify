import GapCompatibleData.Article

namespace GapCompatibleData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ S T
  exact inf_comm S T⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ S T
  exact inf_comm S T⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ S T
  exact inf_comm S T⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X _ x y F rfl h
  exact Filter.pure_injective (congrArg Subtype.val h)⟩

end GapCompatibleData.Proofs
