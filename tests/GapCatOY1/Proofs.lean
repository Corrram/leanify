import GapCatOY1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatOY1.Proofs
open GapCatOY1 Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ X; simp only [OYOverOf.toOver_over, Functor.id_comp]; infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ X; simp only [OYUnderOf.toUnder_under, Functor.id_comp]; infer_instance⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; simp_all, by
  unfold claim2
  intro C _ X F ⟨e⟩; rw [dite_eq_left ⟨rfl, rfl⟩]; exact ⟨Over.mapId X ≪≫ e⟩⟩

theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; simp_all, by
  unfold claim3
  intro C _ X F ⟨e⟩; rw [dite_eq_left ⟨rfl, rfl⟩]; exact ⟨Under.mapId X ≪≫ e⟩⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; simp_all, by
  unfold claim4
  intro C _ X Y Z f g F G ⟨⟨eF⟩, ⟨eG⟩⟩
  rw [dite_eq_left ⟨rfl, rfl⟩] at eF eG ⊢; exact ⟨Over.mapComp f g ≪≫ NatIso.hcomp eF eG⟩⟩

theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; simp_all, by
  unfold claim5
  intro C _ X Y f F V ⟨⟨eF⟩, ⟨eV⟩⟩
  rw [dite_eq_left ⟨rfl, rfl⟩] at eF
  exact ⟨(Over.mapForget f).symm ≪≫ NatIso.hcomp eF eV⟩⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; simp_all, by
  unfold claim6
  intro C _ X Y f F U ⟨⟨eF⟩, ⟨eU⟩⟩
  rw [dite_eq_left ⟨rfl, rfl⟩] at eF
  exact ⟨(Under.mapForget f).symm ≪≫ NatIso.hcomp eF eU⟩⟩

theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; simp_all, by
  unfold claim7
  intro C _ _ X Y f G ⟨e⟩
  rw [dite_eq_left ⟨rfl, rfl⟩] at e ⊢; exact ⟨(Over.mapPullbackAdj f).ofNatIsoRight e⟩⟩

theorem proof8 : obligation8 := ⟨by unfold meaningful8; intros; simp_all, by
  unfold claim8
  intro C _ _ X F ⟨e⟩; rw [dite_eq_left ⟨rfl, rfl⟩]; exact ⟨Over.pullbackId ≪≫ e⟩⟩

theorem proof9 : obligation9 := ⟨by unfold meaningful9; intros; simp_all, by
  unfold claim9
  intro C _ _ X Y f G ⟨e⟩
  rw [dite_eq_left ⟨rfl, rfl⟩] at e ⊢; exact ⟨(Under.mapPushoutAdj f).ofNatIsoRight e⟩⟩

theorem proof10 : obligation10 := ⟨by unfold meaningful10; intros; simp_all, by
  unfold claim10
  intro C _ _ X F ⟨e⟩; rw [dite_eq_left ⟨rfl, rfl⟩]; exact ⟨Under.pushoutId ≪≫ e⟩⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  intro C _ _ X S ⟨e⟩; exact ⟨(Over.forgetAdjStar X).ofNatIsoRight e⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12
  intro C _ _ X U ⟨e⟩; exact ⟨(Under.costarAdjForget X).ofNatIsoRight e⟩⟩

theorem proof13 : obligation13 := ⟨by unfold meaningful13; intros; simp_all, by
  unfold claim13
  intro C _ D _ F X Y ⟨h, _⟩; subst h; split_ifs with h
  swap; · exact absurd rfl h
  simp only [OYOverCast_rfl, OYOverOf.toOver_over, OYOverOf.ofOver_over, Functor.id_comp, Functor.comp_id]
  infer_instance⟩

theorem proof14 : obligation14 := ⟨by unfold meaningful14; intros; simp_all, by
  unfold claim14
  intro C _ D _ F X Y ⟨h, _⟩; subst h; split_ifs with h
  swap; · exact absurd rfl h
  simp only [OYUnderCast_rfl, OYUnderOf.toUnder_under, OYUnderOf.ofUnder_under, Functor.id_comp, Functor.comp_id]
  infer_instance⟩

theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15
  intro C _ W X hW
  exact { id_mem := fun A => hW.id_mem A.left
          comp_mem := fun f g hf hg => hW.comp_mem f.left g.left hf hg }⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16
  intro C _ W X hW
  exact { id_mem := fun A => hW.id_mem A.right
          comp_mem := fun f g hf hg => hW.comp_mem f.right g.right hf hg }⟩

theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17
  intro C _ _ X A; exact Abelian.pseudoEqual_refl.refl _⟩

theorem proof18 : obligation18 := ⟨by unfold meaningful18; intros; simp_all, by
  unfold claim18
  intro C _ X Y Z f g F G ⟨⟨eF⟩, ⟨eG⟩⟩
  rw [dite_eq_left ⟨rfl, rfl⟩] at eF eG ⊢; exact ⟨Under.mapComp f g ≪≫ NatIso.hcomp eG eF⟩⟩

theorem proof19 : obligation19 := ⟨by unfold meaningful19; intros; simp_all, by
  unfold claim19
  intro C _ _ X Y Z f g F G ⟨⟨eF⟩, ⟨eG⟩⟩
  rw [dite_eq_left ⟨rfl, rfl⟩] at eF eG ⊢; exact ⟨Over.pullbackComp f g ≪≫ NatIso.hcomp eG eF⟩⟩

end GapCatOY1.Proofs
