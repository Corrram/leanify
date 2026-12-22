import GapBundledStructureConversions.Article

namespace GapBundledStructureConversions.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,T,M⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,e⟩
  let _ := s
  exact Hom.ext (fun x => rfl)⟩

end GapBundledStructureConversions.Proofs
