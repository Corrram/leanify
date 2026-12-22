import GapConstructibleSetPullbacks.Article

namespace GapConstructibleSetPullbacks.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,f,A⟩
  exact PrimeSpectrum.BasicConstructibleSetData.toSet_map f A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,f,A⟩
  exact PrimeSpectrum.ConstructibleSetData.toSet_map f A⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,f⟩
  exact AlgebraicGeometry.Polynomial.isOpen_imageOfDf⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,A,C,h⟩
  exact Finset.le_sup (f := fun D : PrimeSpectrum.BasicConstructibleSetData (Polynomial R) => ∑ i, (D.g i).degree.succ) h.down⟩

end GapConstructibleSetPullbacks.Proofs
