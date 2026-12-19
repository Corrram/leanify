import GapImagesOfHomogeneousSubsemiringAssembly.Article

namespace GapImagesOfHomogeneousSubsemiringAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.m
  exact D.h D.i D.t⟩

end GapImagesOfHomogeneousSubsemiringAssembly.Proofs
