import GapPrincipalLocalizations.Article

namespace GapPrincipalLocalizations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ S _ d h
  exact IsUnit.map (IsLocalization.Away.lift (S := Localization.Away d.2.1.val) d.2.1.val (g := d.1) d.2.1.property) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ S _ d h
  exact IsUnit.map (IsLocalization.Away.map (Localization.Away d.2.1.val) (Localization.Away (d.1 d.2.1.val)) d.1 d.2.1.val) h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ S _ d h
  have hu := IsUnit.map (IsLocalization.Away.map (Localization.Away d.2.1.val) (Localization.Away (d.1 d.2.1.val)) d.1 d.2.1.val) h
  exact IsUnit.map (IsLocalization.atUnit S (Localization.Away (d.1 d.2.1.val)) (d.1 d.2.1.val) d.2.1.property).symm hu⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ x y u _ h
  exact IsUnit.map (IsLocalization.Away.awayToAwayRight u.1 y : Localization.Away u.1 →+* Localization.Away (u.1 * y)) h⟩

end GapPrincipalLocalizations.Proofs
