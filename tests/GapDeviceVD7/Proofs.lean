import GapDeviceVD7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVD7.Proofs
open GapDeviceVD7 Leanify.Types CategoryTheory

/- chaintrunc -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; assumption, by
  unfold claim0; intros; rename_i p _ K h; have h₁ := h.op.truncGE (ComplexShape.embeddingUpIntLE ⌊p⌋).op; exact HomologicalComplex.Acyclic.unop fun n => (HomologicalComplex.extend_exactAt_iff _ (ComplexShape.embeddingUpIntLE ⌊p⌋).op rfl).1 (h₁ _)⟩
/- extendmapiso -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; assumption, by
  unfold claim1; intros; rename_i h; have := h; exact inferInstanceAs (IsIso ((ComplexShape.Embedding.extendFunctor (ComplexShape.embeddingUpIntLE _) _).map _))⟩
/- restrictmapiso -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2; intros; rename_i h; have := h; exact inferInstanceAs (IsIso ((ComplexShape.Embedding.restrictionFunctor (ComplexShape.embeddingUpIntLE _) _).map _))⟩
/- chainrestriction -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; rename_i p hp n hn K M; obtain ⟨⟨a, rfl⟩, h⟩ := hn; obtain ⟨b, rfl⟩ := hp; lift a to ℕ using (by exact_mod_cast h); exact ⟨⟨b, by simp⟩, fun _ => ⟨⟨a, by simp⟩, ⟨b - a, by simp⟩⟩⟩, by
  unfold claim3; intros; rename_i p hp n hn K M hM; obtain ⟨⟨a, rfl⟩, h⟩ := hn; obtain ⟨b, rfl⟩ := hp; lift a to ℕ using (by exact_mod_cast h); subst hM
  exact congrArg (HomologicalComplex.X K) (by rw [← Int.cast_sub, Int.floor_intCast, Int.floor_intCast]; simp)⟩
/- schemeover -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact h.comp_over⟩
/- partialrefl -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; exact ⟨h, h, AlgebraicGeometry.Scheme.PartialMap.equiv.refl _⟩⟩
/- rationaldominant -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; obtain ⟨hf, h⟩ := h; refine ⟨h, (AlgebraicGeometry.Scheme.PartialMap.isDominant_toRationalMap_iff _).2 ?_⟩; have := h.1; exact inferInstanceAs (AlgebraicGeometry.IsDominant ((AlgebraicGeometry.Scheme.Hom.isoOpensRange _).inv ≫ _))⟩
/- rationalover -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i X Y U S j f p q h; obtain ⟨h, h₁⟩ := h; let _ : AlgebraicGeometry.Scheme.Over X S := ⟨p⟩; let _ : AlgebraicGeometry.Scheme.Over Y S := ⟨q⟩; exact ⟨h, ⟨_, h₁, rfl⟩⟩⟩
/- partialover -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact h.1⟩

end GapDeviceVD7.Proofs
