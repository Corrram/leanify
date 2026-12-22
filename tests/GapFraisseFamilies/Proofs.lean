import GapFraisseFamilies.Article

namespace GapFraisseFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X h
  let : FirstOrder.Language.IsFraisse X.2 := h
  exact FirstOrder.Language.IsFraisse.jointEmbedding (K := X.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X h
  let : FirstOrder.Language.IsFraisse X.2 := h
  exact FirstOrder.Language.IsFraisse.hereditary (K := X.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X h
  let : FirstOrder.Language.IsFraisse X.2 := h
  exact FirstOrder.Language.IsFraisse.amalgamation (K := X.2)⟩

end GapFraisseFamilies.Proofs
