import GapSquareIdealDifferentials.Article

namespace GapSquareIdealDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,x⟩
  exact (tensorKaehlerQuotKerSqEquiv R S T).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,x,y⟩
  exact map_add (derivationQuotKerSq R S T) x y⟩

end GapSquareIdealDifferentials.Proofs
