import GapFinitelySupportedFibers.Article

namespace GapFinitelySupportedFibers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, B, M, z, i, f⟩
  exact congrArg (fun g => (⟨I, B, M, z, i, g⟩ : MarkedFiberFunction)) (Finsupp.split_embSigma_self (ι := B) f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, B, M, z, i, f⟩
  rfl⟩

end GapFinitelySupportedFibers.Proofs
