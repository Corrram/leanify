import GapMahlerCoordinates.Article

namespace GapMahlerCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,⟨h⟩,x⟩
  exact (PadicInt.mahlerEquiv (p := p) (PadicInt p)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,⟨h⟩,a,ha⟩
  exact PadicInt.hasSum_mahlerSeries ha⟩

end GapMahlerCoordinates.Proofs
