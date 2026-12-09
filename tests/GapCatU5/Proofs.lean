import GapCatU5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatU5.Proofs
open GapCatU5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _; exact (inferInstance : (CategoryTheory.MorphismProperty.monomorphisms C).IsMultiplicative)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _; exact (inferInstance : (CategoryTheory.MorphismProperty.epimorphisms C).IsMultiplicative)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _; exact (inferInstance : (CategoryTheory.MorphismProperty.isomorphisms C).IsStableUnderRetracts)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _; exact (inferInstance : (CategoryTheory.MorphismProperty.isomorphisms C).IsStableUnderBaseChange)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _; exact (inferInstance : (CategoryTheory.MorphismProperty.isomorphisms C).IsStableUnderCobaseChange)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _; exact (inferInstance : (CategoryTheory.MorphismProperty.isomorphisms C).RespectsIso)⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro C _ W h X; exact h.id_mem X⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro C _ W h X Y Z f g hfg; exact h.comp_mem f g hfg.1 hfg.2⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; infer_instance⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro C _ D _ F W h X Y f hf; exact h f hf⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro C _ A _ X Y f _ hX; exact CategoryTheory.ObjectProperty.prop_of_iso _ (CategoryTheory.asIso f) hX⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro C _ D _ F X; exact F.obj_mem_essImage X⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro C _ A B h; exact h.1.of_le h.2⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro C _ A B h; exact h.1.of_le h.2⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro J _ C _ F L ⟨c, hc, ⟨l⟩⟩ M ⟨d, hd, ⟨m⟩⟩; subst hc; subst hd; exact Nonempty.intro (l.conePointUniqueUpToIso m)⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro J _ C _ F L ⟨c, hc, ⟨l⟩⟩ M ⟨d, hd, ⟨m⟩⟩; subst hc; subst hd; exact Nonempty.intro (l.coconePointUniqueUpToIso m)⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro C _ E X Y e f g ⟨w, ⟨l⟩⟩; exact CategoryTheory.Limits.mono_of_isLimit_fork l⟩

end GapCatU5.Proofs
