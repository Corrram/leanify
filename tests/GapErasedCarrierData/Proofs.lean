import GapErasedCarrierData.Article

namespace GapErasedCarrierData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro p
  exact Erased.mk_out p.1⟩

end GapErasedCarrierData.Proofs
