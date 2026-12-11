import GapCatOX1.Article

/-! # Proofs of the claims of `article.tex`

The claims about `$\mathrm{Arr}(C)$` and `$\mathrm{Sub}(X)$` are stated for Mathlib's `Arrow C` and
`Subobject X`, so their proofs are lemmas of Mathlib. The condition of a value in `Sub(X)` (its base is
`X`) holds by `rfl` there; `oxsub` takes it out of the statement.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatOX1.Proofs
open CategoryTheory GapCatOX1 Leanify.Types Limits

syntax "oxsub" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| oxsub $[$l]?) => `(tactic| simp only [OXSubobjectOf.base_sub, OXSubobjectOf.iso_sub,
  OXSubobjectOf.iso_symm_sub, OXSubCast_rfl, and_self, and_true, true_and, dite_true, ↓reduceDIte, eq_self, Subobject.pullback_id] $[$l]?)

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _; exact ⟨fun Y => ⟨Arrow.mk (𝟙 Y), ⟨Iso.refl _⟩⟩⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _; exact ⟨fun Y => ⟨Arrow.mk (𝟙 Y), ⟨Iso.refl _⟩⟩⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ _ _ A B D ⟨e⟩
  exact ⟨(MonoidalCategory.Arrow.PushoutProduct.braiding B A) ≪≫ e⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ X P; infer_instance⟩
theorem proof4 : obligation4 := ⟨fun _ _ _ _ _ _ h => ⟨rfl, h.1⟩, by
  unfold claim4; intro C _ X A K f ⟨hf, ⟨e⟩⟩
  split
  · oxsub; exact ⟨Subobject.underlyingIso f ≪≫ e⟩
  · rename_i h; exact absurd ⟨rfl, hf⟩ h⟩
theorem proof5 : obligation5 := ⟨fun _ _ _ _ _ _ _ _ _ => rfl, by
  unfold claim5; intro C _ _ _ X Y K f ⟨e⟩
  oxsub
  exact ⟨kernelSubobjectIso f ≪≫ e⟩⟩
theorem proof6 : obligation6 := ⟨fun _ _ _ _ _ _ _ _ => rfl, by
  unfold claim6; intro C _ _ X Y K f ⟨e⟩
  oxsub
  exact ⟨imageSubobjectIso f ≪≫ e⟩⟩
theorem proof7 : obligation7 := ⟨fun _ _ _ _ _ _ _ _ => rfl, by
  unfold claim7; intro C _ _ X Y K f ⟨hf, ⟨e⟩⟩
  oxsub
  exact ⟨imageSubobjectIso f ≪≫ imageMonoIsoSource f ≪≫ e⟩⟩
theorem proof8 : obligation8 := ⟨fun _ _ _ _ _ _ _ _ _ => rfl, by
  unfold claim8; intro C _ _ X Y K f g ⟨e⟩
  oxsub
  exact ⟨equalizerSubobjectIso f g ≪≫ e⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro C _ X W P Q f ⟨⟨h, hf⟩, hle⟩
  exact ⟨h, Subobject.factors_of_le _ hle hf⟩⟩
theorem proof10 : obligation10 := ⟨fun _ _ _ _ _ _ h => h.1, by
  unfold claim10; intro C _ X W P f h
  have := h.2
  exact mono_of_mono_fac (Subobject.factorThru_arrow _ _ _)⟩
theorem proof11 : obligation11 := ⟨fun _ _ _ _ _ h => h, by
  unfold claim11; intro C _ X P Q h
  exact mono_of_mono_fac (Subobject.ofLE_arrow _)⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro C _ _ X P Q; exact inf_le_left⟩
theorem proof13 : obligation13 := ⟨fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, by
  unfold claim13; intro C _ _ Y K P ⟨e⟩
  oxsub
  exact ⟨e⟩⟩
theorem proof14 : obligation14 := ⟨fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, by
  unfold claim14; intro C _ _ X Y f P; infer_instance⟩
theorem proof15 : obligation15 := ⟨fun _ _ _ _ _ _ h => ⟨rfl, rfl, h⟩, by
  unfold claim15; intro C _ X Y f P _; infer_instance⟩
theorem proof16 : obligation16 := ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩, by
  unfold claim16; intro C _ _ _ X Y Z K f h ⟨⟨e⟩, hh⟩
  oxsub at e ⊢
  exact ⟨imageSubobjectCompIso f h ≪≫ e⟩⟩
theorem proof17 : obligation17 := ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩, by
  unfold claim17; intro C _ _ _ W X Y K f g ⟨⟨e⟩, hf⟩
  oxsub at e ⊢
  exact ⟨kernelSubobjectIsoComp f g ≪≫ e⟩⟩

end GapCatOX1.Proofs
