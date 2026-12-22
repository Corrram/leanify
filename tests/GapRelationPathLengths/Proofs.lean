import GapRelationPathLengths.Article

namespace GapRelationPathLengths.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,n,f,h⟩
  exact (Fintype.card_fin _).symm⟩

end GapRelationPathLengths.Proofs
