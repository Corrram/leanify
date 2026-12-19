import GapPadicCompletionCoordinates.Article

namespace GapPadicCompletionCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,x⟩
  let hp : Fact p.val.Prime := ⟨p.property⟩
  exact (Padic.adicCompletionEquiv ℤ p).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,x⟩
  let hp : Fact p.val.Prime := ⟨p.property⟩
  let localAlg : Algebra ℤ ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ) |>.symm p).adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (PadicInt.adicCompletionIntegersEquiv ℤ p).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨p,⟨h⟩,x,y⟩
  exact map_add (PadicInt.Coe.ringHom (p := p)) x y⟩

end GapPadicCompletionCoordinates.Proofs
