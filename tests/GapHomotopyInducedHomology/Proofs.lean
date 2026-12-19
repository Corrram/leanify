import GapHomotopyInducedHomology.Article

namespace GapHomotopyInducedHomology.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,n,⟨s⟩,⟨t⟩,e⟩
  exact (e.toHomologyIso n).hom_inv_id⟩

end GapHomotopyInducedHomology.Proofs
