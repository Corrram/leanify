import GapImagesOfWittCoefficientAssembly.Article

namespace GapImagesOfWittCoefficientAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  constructor
  · intro h i
    exact congrArg (fun w : WittVector D.p D.A => w.coeff i) h
  · exact fun h => WittVector.ext h⟩

end GapImagesOfWittCoefficientAssembly.Proofs
