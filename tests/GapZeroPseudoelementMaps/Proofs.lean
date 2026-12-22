import GapZeroPseudoelementMaps.Article

namespace GapZeroPseudoelementMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,f⟩
  exact Abelian.Pseudoelement.apply_zero f⟩

end GapZeroPseudoelementMaps.Proofs
