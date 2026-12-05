import GapAlgebra.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAlgebra.Proofs
open GapAlgebra Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ _ _ a b h c hc; exact mul_le_mul_of_nonneg_right h hc⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro M _ _ _ a b h c; exact add_le_add_left h c⟩
theorem proof2 : obligation2 := ⟨True.intro, by unfold claim2; intro R _ _ _ a; exact add_zero a⟩
theorem proof3 : obligation3 := ⟨True.intro, by unfold claim3; intro M _ _ _ a; exact add_zero a⟩
theorem proof4 : obligation4 := ⟨True.intro, by unfold claim4; intro X _ _; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X A B h; funext s
  have h' : IsCompl A B := h
  apply propext; constructor
  · rintro ⟨ha, hb⟩
    have h2 : (A ⊓ B) s := ⟨ha, hb⟩
    rw [h'.inf_eq_bot] at h2
    exact fun _ => h2 |> fun h3 => h3.elim
  · intro hf; exact absurd True.intro hf⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro M _ _ _ a b h c; exact mul_le_mul_left h c⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro M _ _ _ a b c h; exact le_of_add_le_add_right h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro G _ _ _ a h; exact neg_nonpos.mpr h⟩
theorem proof9 : obligation9 := ⟨True.intro, by unfold claim9; intro G _ _ _ a; exact add_zero a⟩
theorem proof10 : obligation10 := ⟨True.intro, by unfold claim10; intro G _ _ _ a; exact mul_one a⟩
theorem proof11 : obligation11 := ⟨True.intro, by unfold claim11; intro X _ _ _; infer_instance⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro E _ _ A _ x hx; exact hx.1⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro E _ _ A; exact convex_convexHull ℝ A⟩
theorem proof14 : obligation14 := ⟨True.intro, by unfold claim14; intro X _ A; exact isClosed_frontier⟩
theorem proof15 : obligation15 := ⟨True.intro, by unfold claim15; intro X _ A; exact Metric.diam_nonneg⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro G _ g; exact ⟨Subgroup.centralizer {g}, rfl⟩⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro R _ a
  refine ⟨⟨(Ideal.span {a}).toAddSubgroup, rfl⟩, fun _ _ => trivial, fun s _ x hx => ?_⟩
  exact ⟨(Ideal.span {a}).mul_mem_left s hx, (Ideal.span {a}).mul_mem_right s hx⟩⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ A hA; exact isClosed_compl_iff.mpr hA⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro G _ H
  exact ⟨Subgroup.normalizer H, by ext g; exact Subgroup.mem_normalizer_iff⟩⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro G _ g; exact ⟨g, IsConj.refl g⟩⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro G _ g; exact ⟨Subgroup.zpowers g, rfl⟩⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro X A; funext z
  exact propext ⟨fun h => absurd h.1 h.2, fun h => absurd True.intro h⟩⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro X A z
  exact ⟨fun _ => trivial, fun _ => by by_cases h : A z; exacts [Or.inl h, Or.inr h]⟩⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro X _ x r hr; exact Metric.mem_ball_self hr⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro X _ x; exact Metric.isOpen_ball⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro X _ A h; exact TotallyBounded.isBounded h⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro G _ _ _ U hU; exact hU.inv⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro X _ A hA hX; have := hX; exact hA.isComplete⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro G _ X _ x; exact MulAction.mem_orbit_self x⟩
theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intro G _ X _ g x; exact MulAction.mem_orbit x g⟩
theorem proof31 : obligation31 := ⟨True.intro, by
  unfold claim31; intro G _ X _ x; exact (MulAction.stabilizer G x).one_mem⟩
theorem proof32 : obligation32 := ⟨True.intro, by
  unfold claim32; intro K _ V _ _ A _ p q v hv
  subst hv; exact vsub_vadd p q⟩
theorem proof33 : obligation33 := ⟨True.intro, by
  unfold claim33; intro K _ V _ _ A _ p v w; exact add_vadd v w p⟩

end GapAlgebra.Proofs
