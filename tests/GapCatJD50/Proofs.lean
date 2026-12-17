import GapCatJD50.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD50.Proofs
open GapCatJD50 Leanify.Types CategoryTheory

theorem c2 {C : Type} [Leanify.Types.SmallCategory C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : JDChain2Of f g = ⟨2, ComposableArrows.mk₂ f g⟩ := by
  rw [JDChain2Of, dite_eq_left rfl]; simp
theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
/- catri -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro D _ C _ F X V v Y Z g P Q S R h0 h2 h3 h4; rw [h4]; exact (congrArg (fun k : ArrowsOf D => k.1) h2).symm, by
  unfold claim0
  intro D _ C _ F X V v Y Z g P Q S R h0 h2 h3 h4 hR
  subst h0 h3 h4
  cases h2
  have e : R = ⟨2, ComposableArrows.mk₂ (F.map g) Q.hom⟩ := hR.trans (c2 _ _)
  subst e
  intro h
  exact ⟨CostructuredArrow.homMk g (arrEq h), rfl⟩⟩
/- catriback -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro D _ C _ F X V v Y Z g P Q S R h h0 h2 h3 h4; rw [h4]; exact (congrArg (fun k : ArrowsOf D => k.1) h2).symm, by
  unfold claim1
  intro D _ C _ F X V v Y Z g P Q S R h h0 h2 h3 h4 hR hh
  subst h0 h3 h4
  cases h2
  have e : R = ⟨2, ComposableArrows.mk₂ (F.map g) Q.hom⟩ := hR.trans (c2 _ _)
  subst e
  have := arrEq hh
  subst this
  exact congrArg (fun k => (⟨_, _, k⟩ : ArrowsOf D)) (CostructuredArrow.w h)⟩
/- caexists -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D _ C _ F X W Z f h
  subst h
  exact ⟨CostructuredArrow.mk f, rfl, rfl⟩⟩
/- caend -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro D _ C _ F X W Z f h
  obtain ⟨h, ⟨hF⟩⟩ := h
  subst h
  have := hF.full
  have := hF.faithful
  exact ⟨_, ⟨CostructuredArrow.mkIdTerminal (Y := Z) (S := F)⟩⟩⟩
/- caiso -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro D _ C _ F X P Q h S hS hh
  subst hS
  exact @isIso_of_reflects_iso _ _ _ _ _ _ h (CostructuredArrow.proj F X) hh _⟩
/- caval -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro D _ C _ F X P Q h S hS
  subst hS
  rfl⟩

end GapCatJD50.Proofs
