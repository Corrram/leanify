import GapCofanApexComparisons.Article

namespace GapCofanApexComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,F,s,t,e,⟨h⟩⟩
  exact (Cofan.ext (c₁ := s) (c₂ := t) e h).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,I,F,s,t,e,⟨h⟩⟩
  exact (Cofan.extInv (c₁ := s) (c₂ := t) e h).hom_inv_id⟩

end GapCofanApexComparisons.Proofs
