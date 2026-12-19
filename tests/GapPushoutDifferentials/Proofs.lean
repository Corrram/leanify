import GapPushoutDifferentials.Article

namespace GapPushoutDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,U,u,d,g,⟨m⟩,⟨h⟩,x⟩
  exact (KaehlerDifferential.tensorKaehlerEquiv R S U T).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,U,u,d,g,⟨m⟩,⟨h⟩,x⟩
  exact (KaehlerDifferential.tensorKaehlerEquivBase R S U T).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,U,u,d,g,⟨m⟩,⟨h⟩,x,y⟩
  exact map_add (KaehlerDifferential.derivationTensorProduct R S U T) x y⟩

end GapPushoutDifferentials.Proofs
