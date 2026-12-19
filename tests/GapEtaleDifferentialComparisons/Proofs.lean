import GapEtaleDifferentialComparisons.Article

namespace GapEtaleDifferentialComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,⟨h⟩,x⟩
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,M,⟨h⟩,x⟩
  exact (Algebra.tensorH1CotangentOfIsLocalization R T M).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,P,i⟩
  rfl⟩

end GapEtaleDifferentialComparisons.Proofs
