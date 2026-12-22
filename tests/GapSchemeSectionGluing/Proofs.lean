import GapSchemeSectionGluing.Article

namespace GapSchemeSectionGluing.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨D,F,s,h,j⟩
  exact D.sheafValGluedMk_val (F := F) s h.down j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,d,i⟩
  exact d.ι_toBase i⟩

end GapSchemeSectionGluing.Proofs
