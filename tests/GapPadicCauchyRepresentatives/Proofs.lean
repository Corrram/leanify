import GapPadicCauchyRepresentatives.Article

namespace GapPadicCauchyRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,⟨h⟩,x,⟨k⟩⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,⟨h⟩,f⟩
  exact Padic.exi_rat_seq_conv_cauchy f⟩

end GapPadicCauchyRepresentatives.Proofs
