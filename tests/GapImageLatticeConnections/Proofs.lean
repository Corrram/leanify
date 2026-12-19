import GapImageLatticeConnections.Article

namespace GapImageLatticeConnections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,f⟩
  intro S T
  exact Set.image_subset_iff⟩

end GapImageLatticeConnections.Proofs
