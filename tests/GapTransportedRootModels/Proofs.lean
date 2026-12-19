import GapTransportedRootModels.Article

namespace GapTransportedRootModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,f,e⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,f,h,e⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,T,t,b,f,h,x,⟨k⟩⟩
  exact h.liftHom_root k⟩

end GapTransportedRootModels.Proofs
