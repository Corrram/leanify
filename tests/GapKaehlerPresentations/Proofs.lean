import GapKaehlerPresentations.Article

namespace GapKaehlerPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,x⟩
  exact (KaehlerDifferential.quotKerTotalEquiv R S).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,x,y⟩
  exact map_add (KaehlerDifferential.DLinearMap R S) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,x,y⟩
  exact map_add (KaehlerDifferential.fromIdeal R S) x y⟩

end GapKaehlerPresentations.Proofs
