import GapRelativeCoverSieves.Article

namespace GapRelativeCoverSieves.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,X,U,h⟩
  let := h.down
  exact Scheme.Cover.overEquiv_generate_toPresieveOver_eq_ofArrows (X := X) U⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,X,R⟩
  exact Scheme.mem_smallGrothendieckTopology (P := @IsOpenImmersion) X R⟩

end GapRelativeCoverSieves.Proofs
