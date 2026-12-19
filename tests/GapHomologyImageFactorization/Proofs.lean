import GapHomologyImageFactorization.Article

namespace GapHomologyImageFactorization.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  let := x.e
  let := x.m
  exact congrArg (fun y => (⟨x.U, x.S.opcycles, CategoryTheory.CategoryStruct.comp x.z y⟩ : Leanify.Types.ArrowsOf C)) (CategoryTheory.ShortComplex.HomologyData.ofEpiMonoFactorisation.isoImage_ι x.S x.a x.b x.h)⟩

end GapHomologyImageFactorization.Proofs
