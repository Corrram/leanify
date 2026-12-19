import GapImagesOfHomologyMapAssembly.Article

namespace GapImagesOfHomologyMapAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.c
  let _ := D.z
  exact CategoryTheory.ShortComplex.HomologyMapData.comm (CategoryTheory.ShortComplex.HomologyMapData.mk (φ := D.f) (h₁ := D.a) (h₂ := D.b) (CategoryTheory.ShortComplex.LeftHomologyMapData.mk D.i D.l D.ci D.cf D.cp) (CategoryTheory.ShortComplex.RightHomologyMapData.mk D.q D.r D.cq D.cg D.cr))⟩

end GapImagesOfHomologyMapAssembly.Proofs
