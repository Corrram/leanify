import GapCochainConnectionDegrees.Article

namespace GapCochainConnectionDegrees.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,v,a,K,L⟩
  intro n
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,v,a,X⟩
  intro Y Z f g
  exact CochainComplex.MappingConeCompHomotopyEquiv.hom_inv_id f g⟩

end GapCochainConnectionDegrees.Proofs
