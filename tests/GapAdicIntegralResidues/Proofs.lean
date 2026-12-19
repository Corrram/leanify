import GapAdicIntegralResidues.Article

namespace GapAdicIntegralResidues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,⟨h⟩,f,⟨hi⟩,n⟩
  exact PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p hi n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,⟨h⟩,x,y⟩
  exact PadicInt.nthHomSeq_add (PadicInt.zmod_cast_comp_toZModPow (p := p)) x y⟩

end GapAdicIntegralResidues.Proofs
