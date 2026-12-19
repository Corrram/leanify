import GapImagesOfLeibnizConstruction.Article

namespace GapImagesOfLeibnizConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  exact (Derivation.mk' D.d D.h).map_one_eq_zero⟩

end GapImagesOfLeibnizConstruction.Proofs
