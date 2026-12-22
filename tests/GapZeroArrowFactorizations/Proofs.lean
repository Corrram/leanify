import GapZeroArrowFactorizations.Article

namespace GapZeroArrowFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,z,X,Y⟩
  exact IsLimit.lift_self (KernelFork.IsLimit.ofι' (𝟙 X) (show 𝟙 X ≫ (0 : X ⟶ Y) = 0 from Category.id_comp _) (fun k _ => ⟨k, Category.comp_id _⟩))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,z,X,Y⟩
  exact IsColimit.desc_self (CokernelCofork.IsColimit.ofπ' (𝟙 Y) (show (0 : X ⟶ Y) ≫ 𝟙 Y = 0 from Category.comp_id _) (fun k _ => ⟨k, Category.id_comp _⟩))⟩

end GapZeroArrowFactorizations.Proofs
