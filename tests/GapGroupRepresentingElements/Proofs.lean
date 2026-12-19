import GapGroupRepresentingElements.Article

namespace GapGroupRepresentingElements.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  have h := CategoryTheory.congr_fun (GrpCat.coyonedaObjIsoForget.inv_hom_id_app (GrpCat.of G)) (show ((CategoryTheory.forget GrpCat).obj (GrpCat.of G)) from x)
  exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ x
  have h := CategoryTheory.congr_fun (CommGrpCat.coyonedaObjIsoForget.inv_hom_id_app (CommGrpCat.of G)) (show ((CategoryTheory.forget CommGrpCat).obj (CommGrpCat.of G)) from x)
  exact h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ x
  have h := CategoryTheory.congr_fun (AddGrpCat.coyonedaObjIsoForget.inv_hom_id_app (AddGrpCat.of G)) (show ((CategoryTheory.forget AddGrpCat).obj (AddGrpCat.of G)) from x)
  exact h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ x
  have h := CategoryTheory.congr_fun (AddCommGrpCat.coyonedaObjIsoForget.inv_hom_id_app (AddCommGrpCat.of G)) (show ((CategoryTheory.forget AddCommGrpCat).obj (AddCommGrpCat.of G)) from x)
  exact h⟩

end GapGroupRepresentingElements.Proofs
