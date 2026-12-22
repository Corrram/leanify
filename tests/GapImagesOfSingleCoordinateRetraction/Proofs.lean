import GapImagesOfSingleCoordinateRetraction.Article

namespace GapImagesOfSingleCoordinateRetraction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.d
  exact Pi.single_eq_same (M := fun _ : D.I => D.M) D.i D.v⟩

end GapImagesOfSingleCoordinateRetraction.Proofs
