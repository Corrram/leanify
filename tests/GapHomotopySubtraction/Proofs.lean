import GapHomotopySubtraction.Article

namespace GapHomotopySubtraction.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,f,g,x⟩
  exact (Homotopy.equivSubZero (f := f) (g := g)).symm_apply_apply x⟩

end GapHomotopySubtraction.Proofs
