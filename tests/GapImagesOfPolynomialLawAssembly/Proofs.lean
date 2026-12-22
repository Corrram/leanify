import GapImagesOfPolynomialLawAssembly.Article

namespace GapImagesOfPolynomialLawAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.n
  let _ := D.a
  let _ := D.b
  let _ := D.s
  let _ := D.t
  let _ := D.u
  let _ := D.v
  exact congrFun (D.h D.p) D.y⟩

end GapImagesOfPolynomialLawAssembly.Proofs
