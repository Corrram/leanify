import GapCoinvariantFamilies.Article

namespace GapCoinvariantFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,I,d,x⟩
  exact (Representation.coinvariantsFinsuppLEquiv ρ I).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,ρ,I,d,x⟩
  exact (Representation.coinvariantsFinsuppLEquiv ρ I).symm_apply_apply x⟩

end GapCoinvariantFamilies.Proofs
