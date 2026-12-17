import GapCatJD49.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD49.Proofs
open GapCatJD49 Leanify.Types CategoryTheory

theorem c2 {C : Type} [Leanify.Types.SmallCategory C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : JDChain2Of f g = ⟨2, ComposableArrows.mk₂ f g⟩ := by
  rw [JDChain2Of, dite_eq_left rfl]; simp
theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
/- satri -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro D _ C _ F X W u Y Z g P Q S R h0 h1 h3 h4; rw [h3]; exact congrArg (fun k : ArrowsOf D => k.2.1) h1, by
  unfold claim0
  intro D _ C _ F X W u Y Z g P Q S R h0 h1 h3 h4 hR
  subst h0 h3 h4
  cases h1
  have e : R = ⟨2, ComposableArrows.mk₂ P.hom (F.map g)⟩ := hR.trans (c2 _ _)
  subst e
  intro h
  exact ⟨StructuredArrow.homMk g (arrEq h), rfl⟩⟩
/- satriback -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro D _ C _ F X W u Y Z g P Q S R h h0 h1 h3 h4; rw [h3]; exact congrArg (fun k : ArrowsOf D => k.2.1) h1, by
  unfold claim1
  intro D _ C _ F X W u Y Z g P Q S R h h0 h1 h3 h4 hR hh
  subst h0 h3 h4
  cases h1
  have e : R = ⟨2, ComposableArrows.mk₂ P.hom (F.map g)⟩ := hR.trans (c2 _ _)
  subst e
  have := arrEq hh
  subst this
  exact congrArg (fun k => (⟨_, _, k⟩ : ArrowsOf D)) (StructuredArrow.w h)⟩
/- saexists -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D _ C _ F X W Z f h
  subst h
  exact ⟨StructuredArrow.mk f, rfl, rfl⟩⟩
/- saend -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro D _ C _ F X W Z f h
  obtain ⟨h, ⟨hF⟩⟩ := h
  subst h
  have := hF.full
  have := hF.faithful
  exact ⟨_, ⟨StructuredArrow.mkIdInitial (Y := Z) (T := F)⟩⟩⟩
/- saiso -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro D _ C _ F X P Q h S hS hh
  subst hS
  exact @isIso_of_reflects_iso _ _ _ _ _ _ h (StructuredArrow.proj X F) hh _⟩
/- saval -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro D _ C _ F X P Q h S hS
  subst hS
  rfl⟩

end GapCatJD49.Proofs
