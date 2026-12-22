import GapAffineModuleNaturality.Article

namespace GapAffineModuleNaturality.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, N, f, U⟩
  exact congrArg (fun g => (⟨R, M, (AlgebraicGeometry.modulesSpecToSheaf.obj (AlgebraicGeometry.tilde N)).presheaf.obj (.op U), g⟩ : AffineSectionArrow)) (AlgebraicGeometry.tilde.toOpen_map_app f U)⟩

end GapAffineModuleNaturality.Proofs
