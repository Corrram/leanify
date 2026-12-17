import GapCatJD67.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD67.Proofs
open GapCatJD67 Leanify.Types CategoryTheory

theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
theorem c2 {C : Type} [Leanify.Types.SmallCategory C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : JDChain2Of f g = ⟨2, ComposableArrows.mk₂ f g⟩ := by
  rw [JDChain2Of, dite_eq_left rfl]; simp
section
variable {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
theorem algmapiso {F G : UFunctorOf C C} (α : F ⟶ G) [IsIso α] : (Endofunctor.Algebra.functorOfNatTrans α).IsEquivalence := (Endofunctor.Algebra.equivOfNatIso (asIso α).symm).isEquivalence_functor
theorem algmapf {F G : UFunctorOf C C} (α : F ⟶ G) : (Endofunctor.Algebra.functorOfNatTrans α).Faithful := ⟨fun h => Endofunctor.Algebra.Hom.ext (congrArg (fun k => k.f) h)⟩
theorem coalgmapiso {F G : UFunctorOf C C} (α : F ⟶ G) [IsIso α] : (Endofunctor.Coalgebra.functorOfNatTrans α).IsEquivalence := (Endofunctor.Coalgebra.equivOfNatIso (asIso α)).isEquivalence_functor
theorem coalgmapf {F G : UFunctorOf C C} (α : F ⟶ G) : (Endofunctor.Coalgebra.functorOfNatTrans α).Faithful := ⟨fun h => Endofunctor.Coalgebra.Hom.ext (congrArg (fun k => k.f) h)⟩
end
/- coalgsq -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro C _ F X Y Z W a b g P Q U S h0 h1 h2; cases h1; rfl, by
  unfold claim0
  intro C _ F X Y Z W a b g P Q U S h0 h1 h2 hS
  subst h0
  cases h1
  cases h2
  have e : S = ⟨2, ComposableArrows.mk₂ P.str (F.map g)⟩ := hS.trans (c2 _ _)
  subst e
  intro h
  exact ⟨⟨g, (arrEq h)⟩, rfl⟩⟩
/- coalgsqback -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro C _ F X Y Z W a b g P Q U S h h0 h1 h2; cases h1; rfl, by
  unfold claim1
  intro C _ F X Y Z W a b g P Q U S h h0 h1 h2 hS hh
  subst h0
  cases h1
  cases h2
  have e : S = ⟨2, ComposableArrows.mk₂ P.str (F.map g)⟩ := hS.trans (c2 _ _)
  subst e
  have := arrEq hh
  subst this
  exact congrArg (fun k => (⟨_, _, k⟩ : ArrowsOf C)) h.h⟩
/- coalglambek -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ F P h
  exact Endofunctor.Coalgebra.Terminal.str_isIso h.some⟩
/- coalgiso -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ F P Q h U hU hh
  subst hU
  have : IsIso h.f := hh
  exact Endofunctor.Coalgebra.iso_of_iso h⟩
/- coalgmono -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ F P Q h U hU hh
  subst hU
  exact @Functor.mono_of_mono_map _ _ _ _ (Endofunctor.Coalgebra.forget F) _ _ _ h hh⟩
/- coalgepi -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ F P Q h U hU hh
  subst hU
  exact @Functor.epi_of_epi_map _ _ _ _ (Endofunctor.Coalgebra.forget F) _ _ _ h hh⟩
/- coalgunder -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ F P Q h U hU
  subst hU
  rfl⟩
/- coalgmapiso -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ F G α T h _
  obtain ⟨β, h1, h2⟩ := h
  have := arrEq h1
  subst this
  have h2 : T = Endofunctor.Coalgebra.functorOfNatTrans α := h2
  rw [h2]
  exact coalgmapiso α⟩
/- coalgmapfaithful -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro C _ F G α T h
  obtain ⟨β, h1, h2⟩ := h
  have := arrEq h1
  subst this
  have h2 : T = Endofunctor.Coalgebra.functorOfNatTrans α := h2
  rw [h2]
  exact coalgmapf α⟩

end GapCatJD67.Proofs
