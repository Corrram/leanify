import GapModularExpansionData.Article

namespace GapModularExpansionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨k,f,g⟩
  exact map_add (ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL k) f g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,⟨f,h⟩,z⟩
  rfl⟩

end GapModularExpansionData.Proofs
