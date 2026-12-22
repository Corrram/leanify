import GapInitialCochainHomology.Article

namespace GapInitialCochainHomology.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X⟩
  exact X.opcycles₀Iso.hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X⟩
  exact X.isoHomologyπ₀.hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X⟩
  exact X.homologyIsoImageICyclesCompPOpcycles.hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R, M, N, f, ⟨p⟩⟩
  exact LinearMap.shortExact_shortComplexKer p⟩

end GapInitialCochainHomology.Proofs
