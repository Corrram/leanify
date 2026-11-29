import TypeKinds.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement
is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeKinds.Proofs
open TypeKinds Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by unfold claim1; intros; infer_instance⟩
theorem proof2 : obligation2 := ⟨True.intro, by unfold claim2; intros; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by unfold claim3; intros; infer_instance⟩
theorem proof4 : obligation4 := ⟨True.intro, fun _ _ => ⟨inferInstance, inferInstance⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by unfold claim5; intros; infer_instance⟩
theorem proof6 : obligation6 := ⟨True.intro, by unfold claim6; intros; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by unfold claim7; intros; infer_instance⟩
theorem proof8 : obligation8 := ⟨True.intro, by unfold claim8; intros; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by unfold claim9; intros; infer_instance⟩
theorem proof10 : obligation10 := ⟨True.intro, by unfold claim10; intros; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by unfold claim11; intros; infer_instance⟩
theorem proof12 : obligation12 := ⟨True.intro, by unfold claim12; intros; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by unfold claim13; intros; infer_instance⟩
theorem proof14 : obligation14 := ⟨True.intro, by unfold claim14; intros; infer_instance⟩
theorem proof15 : obligation15 := ⟨True.intro, by unfold claim15; intros; infer_instance⟩
theorem proof16 : obligation16 := ⟨True.intro, fun _ _ _ s t => mul_comm' s t⟩
theorem proof17 : obligation17 := ⟨True.intro, by unfold claim17; intros; infer_instance⟩
theorem proof18 : obligation18 := ⟨True.intro, by unfold claim18; intros; infer_instance⟩
theorem proof19 : obligation19 := ⟨True.intro, by unfold claim19; intros; infer_instance⟩
theorem proof20 : obligation20 := ⟨True.intro, fun _ _ h => Group.isSolvable_of_comm h⟩
theorem proof21 : obligation21 := ⟨True.intro, by unfold claim21; intros; infer_instance⟩
theorem proof22 : obligation22 := ⟨True.intro, by unfold claim22; intros; infer_instance⟩
theorem proof23 : obligation23 := ⟨True.intro, by unfold claim23; intros; infer_instance⟩
theorem proof24 : obligation24 := ⟨True.intro, by unfold claim24; intros; infer_instance⟩
theorem proof25 : obligation25 := ⟨True.intro, by unfold claim25; intros; infer_instance⟩
theorem proof26 : obligation26 := ⟨True.intro, by unfold claim26; intros; infer_instance⟩
theorem proof27 : obligation27 := ⟨True.intro, by unfold claim27; intros; infer_instance⟩
theorem proof28 : obligation28 := ⟨True.intro, by unfold claim28; intros; infer_instance⟩
theorem proof29 : obligation29 := ⟨True.intro, by unfold claim29; intros; infer_instance⟩
theorem proof30 : obligation30 := ⟨True.intro, by unfold claim30; intros; infer_instance⟩
theorem proof31 : obligation31 := ⟨True.intro, by unfold claim31; intros; infer_instance⟩
theorem proof32 : obligation32 := ⟨True.intro, by unfold claim32; intros; infer_instance⟩
theorem proof33 : obligation33 := ⟨True.intro, by unfold claim33; intros; infer_instance⟩
theorem proof34 : obligation34 := ⟨True.intro, fun _ _ _ _ f hf => by
  have : f = fun t => t⁻¹ := funext hf
  rw [this]
  exact continuous_inv⟩
theorem proof35 : obligation35 := ⟨True.intro, by unfold claim35; intros; infer_instance⟩
theorem proof36 : obligation36 := ⟨True.intro, fun _ _ _ _ _ _ _ => ⟨inferInstance, inferInstance⟩⟩
theorem proof37 : obligation37 := ⟨True.intro, fun _ _ _ _ _ _ _ => ⟨inferInstance, inferInstance⟩⟩
theorem proof38 : obligation38 := ⟨True.intro, by unfold claim38; intros; infer_instance⟩
theorem proof39 : obligation39 := ⟨True.intro, fun _ _ _ _ a b => norm_mul_le a b⟩
theorem proof40 : obligation40 := ⟨True.intro, fun _ _ _ _ _ _ a b => norm_mul_le a b⟩
theorem proof41 : obligation41 := ⟨True.intro, fun _ _ _ _ _ _ _ a => by
  show ‖Star.star a * a‖ = ‖a‖ ^ 2
  rw [CStarRing.norm_star_mul_self, sq]⟩
theorem proof42 : obligation42 := ⟨True.intro, fun _ _ _ _ _ _ _ a b => star_mul a b⟩
theorem proof43 : obligation43 := ⟨True.intro, fun _ _ _ _ _ _ _ a => star_star a⟩
theorem proof44 : obligation44 := ⟨True.intro, by unfold claim44; intros; infer_instance⟩
theorem proof45 : obligation45 := ⟨True.intro, fun _ _ _ _ _ x => lie_self x⟩
theorem proof46 : obligation46 := ⟨True.intro, fun _ _ _ _ _ x y => (lie_skew x y).symm⟩
theorem proof47 : obligation47 := ⟨True.intro, fun _ _ _ _ _ h => h⟩
theorem proof48 : obligation48 := ⟨True.intro, fun _ _ h => h⟩
theorem proof49 : obligation49 := ⟨True.intro, fun _ _ a b => sup_comm a b⟩
theorem proof50 : obligation50 := ⟨True.intro, fun _ _ a b => inf_comm a b⟩
theorem proof51 : obligation51 := ⟨True.intro, by unfold claim51; intros; infer_instance⟩
theorem proof52 : obligation52 := ⟨True.intro, True.intro⟩
theorem proof53 : obligation53 := ⟨True.intro, fun _ _ _ hs => hs.compl⟩
theorem proof54 : obligation54 := ⟨True.intro, fun _ _ _ hs _ ht => hs.union ht⟩
theorem proof55 : obligation55 := ⟨True.intro, by unfold claim55; intros; infer_instance⟩
theorem proof56 : obligation56 := ⟨True.intro, by unfold claim56; intros; infer_instance⟩
theorem proof57 : obligation57 := ⟨True.intro, by unfold claim57; intros; infer_instance⟩
theorem proof58 : obligation58 := ⟨True.intro, by unfold claim58; intros; infer_instance⟩
theorem proof59 : obligation59 := ⟨True.intro, fun _ _ _ _ h => sup_eq_right.mpr h⟩
theorem proof60 : obligation60 := ⟨True.intro, fun _ _ a b c => inf_sup_left a b c⟩
theorem proof61 : obligation61 := ⟨True.intro, fun _ _ _ _ => inf_le_sup⟩
theorem proof62 : obligation62 := ⟨True.intro, fun s t => min_le_right s t⟩
theorem proof63 : obligation63 := ⟨True.intro, fun s t => max_comm s t⟩
theorem proof64 : obligation64 := ⟨True.intro, by unfold claim64; intros; infer_instance⟩

end TypeKinds.Proofs
