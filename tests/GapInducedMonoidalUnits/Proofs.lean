import GapInducedMonoidalUnits.Article

namespace GapInducedMonoidalUnits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,D,v,s,F,⟨h⟩,t⟩
  let _ := Monoidal.induced F t
  exact ((Monoidal.fromInducedCoreMonoidal F t).εIso).hom_inv_id⟩

end GapInducedMonoidalUnits.Proofs
