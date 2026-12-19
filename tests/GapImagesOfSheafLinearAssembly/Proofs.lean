import GapImagesOfSheafLinearAssembly.Article

namespace GapImagesOfSheafLinearAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.c
  exact (PresheafOfModules.mk (R := D.R.obj) D.M D.p D.i D.k).map_smul D.f D.r D.v⟩

end GapImagesOfSheafLinearAssembly.Proofs
