import GapChainFlagTransport.Article

namespace GapChainFlagTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,S⟩
  intro h e
  exact (Flag.map e).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,S⟩
  exact map_sInf LowerSet.iicsInfHom S⟩

end GapChainFlagTransport.Proofs
