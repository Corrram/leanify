import GapCyclicCharacterValues.Article

namespace GapCyclicCharacterValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  erw [CharacterModule.ofSpanSingleton, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, CharacterModule.intSpanEquivQuotAddOrderOf_apply_self, Submodule.liftQSpanSingleton_apply, AddMonoidHom.coe_toIntLinearMap]⟩

end GapCyclicCharacterValues.Proofs
