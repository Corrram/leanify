import GapCatOY2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatOY2.Proofs
open GapCatOY2 Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; simp_all, by
  unfold claim0
  intro C _ _ X Y Z f g F G ⟨⟨eF⟩, ⟨eG⟩⟩
  rw [dite_eq_left ⟨rfl, rfl⟩] at eF eG ⊢; exact ⟨Under.pushoutComp f g ≪≫ NatIso.hcomp eF eG⟩⟩

theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; simp_all, by
  unfold claim1
  intro C _ X Y f _; rw [dite_eq_left ⟨rfl, rfl⟩]
  exact (Over.mapIso (asIso f)).isEquivalence_functor⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; simp_all, by
  unfold claim2
  intro C _ X Y f _; rw [dite_eq_left ⟨rfl, rfl⟩]
  exact (Under.mapIso (asIso f)).isEquivalence_functor⟩

theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; simp_all, by
  unfold claim3
  intro C _ D _ F X Y ⟨h, _⟩; subst h; split_ifs with h
  swap; · exact absurd rfl h
  simp only [OYOverCast_rfl, OYOverOf.toOver_over, OYOverOf.ofOver_over, Functor.id_comp, Functor.comp_id]
  exact (Over.postEquiv X F.asEquivalence).isEquivalence_functor⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; simp_all, by
  unfold claim4
  intro C _ D _ F X Y ⟨h, _⟩; subst h; split_ifs with h
  swap; · exact absurd rfl h
  simp only [OYUnderCast_rfl, OYUnderOf.toUnder_under, OYUnderOf.ofUnder_under, Functor.id_comp, Functor.comp_id]
  exact (Under.postEquiv X F.asEquivalence).isEquivalence_functor⟩

theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; simp_all, by
  unfold claim5
  intro C _ D _ E _ F G X Y Z P Q hX hY ⟨⟨eP⟩, ⟨eQ⟩⟩
  subst hX hY
  rw [dite_eq_left (show F.obj (OYOverOf.base (Over X)) = OYOverOf.base (Over (F.obj X)) from rfl)] at eP
  rw [dite_eq_left (show G.obj (OYOverOf.base (Over (F.obj X))) = OYOverOf.base (Over (G.obj (F.obj X))) from rfl)] at eQ
  rw [dite_eq_left (show (F ⋙ G).obj (OYOverOf.base (Over X)) = OYOverOf.base (Over (G.obj (F.obj X))) from rfl)]
  simp only [OYOverCast_rfl, OYOverOf.toOver_over, OYOverOf.ofOver_over, Functor.id_comp, Functor.comp_id] at eP eQ ⊢
  exact ⟨Over.postComp F G ≪≫ NatIso.hcomp eP eQ⟩⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; simp_all, by
  unfold claim6
  intro C _ _ _ X Y f S P T ⟨eS⟩ ⟨⟨eP⟩, ⟨eT⟩⟩
  rw [dite_eq_left ⟨rfl, rfl⟩] at eP
  exact ⟨(NatIso.hcomp eS eP).symm ≪≫ Over.starPullbackIsoStar f ≪≫ eT⟩⟩

end GapCatOY2.Proofs
