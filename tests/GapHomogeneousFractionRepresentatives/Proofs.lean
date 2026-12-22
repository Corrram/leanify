import GapHomogeneousFractionRepresentatives.Article

namespace GapHomogeneousFractionRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,G,g,U,f⟩
  exact ⟨f.num_mem_deg,f.den_mem_deg⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,G,g,U,f⟩
  exact f.eq_num_div_den⟩

end GapHomogeneousFractionRepresentatives.Proofs
