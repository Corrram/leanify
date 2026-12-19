import GapLocalizingModuleSheaves.Article

namespace GapLocalizingModuleSheaves.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,M,N,e⟩
  exact isLocalizing_iff_of_iso e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,M⟩
  exact isLocalizing_tilde M⟩

end GapLocalizingModuleSheaves.Proofs
