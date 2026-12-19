import GapElementaryMapComparisons.Article

namespace GapElementaryMapComparisons.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,e⟩
  let _ := s
  exact ⟨Hom.ext (fun x => rfl), Hom.ext (fun x => rfl)⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,e⟩
  let _ := s
  exact fun x => rfl⟩

end GapElementaryMapComparisons.Proofs
