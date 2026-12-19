import GapFlatSubmodules.Article

namespace GapFlatSubmodules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, M, ⟨hf⟩, p⟩
  exact (Submodule.toBaseChange.toLinearEquiv A p).bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, M, ⟨hf⟩, p, q⟩
  exact (Submodule.baseChangeOrderEmbedding R M A).le_iff_le⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, M, N, P, f, ⟨hp⟩, ⟨hs⟩⟩
  exact (LinearMap.kerLTensorEquivOfSurjective f hs M).bijective⟩

end GapFlatSubmodules.Proofs
