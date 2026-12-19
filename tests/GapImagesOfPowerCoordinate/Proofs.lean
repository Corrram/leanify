import GapImagesOfPowerCoordinate.Article

namespace GapImagesOfPowerCoordinate.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.e
  exact map_zpow (MonoidHom.mulSingle (fun _ : D.I => D.A) D.i) D.v D.n⟩

end GapImagesOfPowerCoordinate.Proofs
