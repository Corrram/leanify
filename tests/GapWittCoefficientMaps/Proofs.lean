import GapWittCoefficientMaps.Article

namespace GapWittCoefficientMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,n⟩
  exact WittVector.init_add_tail f n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,n,k⟩
  exact WittVector.shift_coeff f n k⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro f
  rfl⟩

end GapWittCoefficientMaps.Proofs
