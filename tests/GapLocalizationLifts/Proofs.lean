import GapLocalizationLifts.Article

namespace GapLocalizationLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d r
  let _ := d.2.2.1
  let _ := d.2.2.2.1
  apply congrArg (Sigma.mk d)
  change (IsLocalization.liftAlgHom (f := d.2.2.2.2.2.val) (S := Localization d.2.2.2.2.1) d.2.2.2.2.2.property) (algebraMap R (Localization d.2.2.2.2.1) r) = d.2.2.2.2.2.val r
  simp [IsLocalization.liftAlgHom_apply]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ b x _ h
  let d := x.1
  let _ := d.2.2.1
  let _ := d.2.2.2.1
  exact (congrArg (IsLocalization.liftAlgHom (f := d.2.2.2.2.2.val) (S := Localization d.2.2.2.2.1) d.2.2.2.2.2.property) h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d r
  let _ := d.2.2.1
  let _ := d.2.2.2.1
  apply congrArg (Sigma.mk d)
  change (IsLocalization.Away.liftAlgHom d.2.2.2.2.1 (f := d.2.2.2.2.2.val) (S := Localization.Away d.2.2.2.2.1) d.2.2.2.2.2.property) (algebraMap R (Localization.Away d.2.2.2.2.1) r) = d.2.2.2.2.2.val r
  simp [IsLocalization.Away.liftAlgHom_apply]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ b x _ h
  let d := x.1
  let _ := d.2.2.1
  let _ := d.2.2.2.1
  exact (congrArg (IsLocalization.Away.liftAlgHom d.2.2.2.2.1 (f := d.2.2.2.2.2.val) (S := Localization.Away d.2.2.2.2.1) d.2.2.2.2.2.property) h).trans (map_zero _)⟩

end GapLocalizationLifts.Proofs
