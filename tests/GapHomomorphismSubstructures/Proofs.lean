import GapHomomorphismSubstructures.Article

namespace GapHomomorphismSubstructures.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,f⟩
  let _ := s
  exact Hom.subtype_comp_codRestrict f _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,f,g⟩
  let _ := s
  exact Hom.ext (fun x => x.property)⟩

end GapHomomorphismSubstructures.Proofs
