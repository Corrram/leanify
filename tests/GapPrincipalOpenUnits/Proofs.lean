import GapPrincipalOpenUnits.Article

namespace GapPrincipalOpenUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, r, p, h⟩
  exact IsLocalization.map_units (AlgebraicGeometry.structurePresheafInCommRingCat R |>.stalk p) (⟨r, h⟩ : p.asIdeal.primeCompl)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, r, p, h⟩
  exact AlgebraicGeometry.StructureSheaf.const_self r _ le_rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, S, f, U, V, ⟨h⟩⟩
  exact map_one (AlgebraicGeometry.StructureSheaf.comap f U V h)⟩

end GapPrincipalOpenUnits.Proofs
