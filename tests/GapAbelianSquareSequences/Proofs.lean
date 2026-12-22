import GapAbelianSquareSequences.Article

namespace GapAbelianSquareSequences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,Z,f,g⟩
  simp [Abelian.PullbackToBiproductIsKernel.pullbackToBiproduct, pullback.condition]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,Z,f,g⟩
  simp [Abelian.BiproductToPushoutIsCokernel.biproductToPushout, pushout.condition]⟩

end GapAbelianSquareSequences.Proofs
