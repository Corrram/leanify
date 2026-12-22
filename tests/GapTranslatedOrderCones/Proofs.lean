import GapTranslatedOrderCones.Article

namespace GapTranslatedOrderCones.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ _ _ x
  ext y
  exact sub_nonneg⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ _ _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ _ _ x
  ext y
  exact one_le_div'⟩

end GapTranslatedOrderCones.Proofs
