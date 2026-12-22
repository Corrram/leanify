import GapPartialModelData.Article

namespace GapPartialModelData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro h ⟨L,M,N,s,t,f⟩ g ⟨rfl,rfl⟩
  rfl⟩

end GapPartialModelData.Proofs
