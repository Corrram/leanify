import GapCatJD43.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD43.Proofs
open GapCatJD43 Leanify.Types CategoryTheory


theorem fibre_iso {K E B : Type} [Leanify.Types.SmallCategory K] [Leanify.Types.SmallCategory E] [Leanify.Types.SmallCategory B] {p : E ⥤ B} {b : B} {J : K ⥤ E} {h : J ⋙ p = (Functor.const K).obj b}
    (hi : (Functor.Fiber.inducedFunctor h).IsIso) {X Y : K} (g : X ⟶ Y) (hg : IsIso (J.map g)) : IsIso g := by
  have := hi.full
  have := hi.faithful
  have lg : p.IsHomLift (𝟙 b) (J.map g) := ((Functor.Fiber.inducedFunctor h).map g).2
  have li : p.IsHomLift (𝟙 b) (CategoryTheory.inv (J.map g)) := by
    have : p.IsHomLift (Iso.refl b).hom (asIso (J.map g)).hom := lg
    exact (inferInstanceAs (p.IsHomLift (Iso.refl b).inv (asIso (J.map g)).inv))
  let j : J.obj Y ⟶ J.obj X := CategoryTheory.inv (J.map g)
  have : IsIso ((Functor.Fiber.inducedFunctor h).map g) :=
    ⟨⟨j, li⟩, Functor.Fiber.hom_ext (IsIso.hom_inv_id (J.map g)), Functor.Fiber.hom_ext (IsIso.inv_hom_id (J.map g))⟩
  exact isIso_of_reflects_iso g (Functor.Fiber.inducedFunctor h)
theorem full_lift {K C E : Type} [Leanify.Types.SmallCategory K] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory E] {D : Set C} {J : K ⥤ C} (h : JDFullSubOnOf Set.univ D J) (F : E ⥤ C)
    (hF : ∀ Y, F.obj Y ∈ D) : ∃ G : E ⥤ K, G ⋙ J = F := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hY : ∀ Y, ∃ X, J.obj X = F.obj Y := fun Y => by have := hF Y; rw [← h₄] at this; exact this
  choose o ho using hY
  refine ⟨{ obj := o, map := fun {X Y} f => J.preimage (eqToHom (ho X) ≫ F.map f ≫ eqToHom (ho Y).symm), map_id := ?_, map_comp := ?_ }, ?_⟩
  · intro X; apply J.map_injective; simp
  · intro X Y Z f g; apply J.map_injective; simp
  · exact CategoryTheory.Functor.ext ho (fun X Y f => by simp)
/- fibrefaithful -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro K _ E _ B _ p b J _ ⟨h, hi⟩
  have := hi.faithful
  exact (inferInstanceAs (Functor.Fiber.inducedFunctor h ⋙ Functor.Fiber.fiberInclusion).Faithful)⟩
/- fibreobj -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro K _ E _ B _ p b J X ⟨h, hi⟩
  exact Functor.congr_obj h X⟩
/- fibreexists -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro K _ E _ B _ p b J _ Y ⟨h, hi⟩ hY
  obtain ⟨Z, hZ⟩ := hi.bijective_obj.2 (⟨Y, hY⟩ : Functor.Fiber p b)
  exact ⟨Z, congrArg Subtype.val hZ⟩⟩
/- fibreiso -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro K _ E _ B _ p b J X Y g ⟨h, hi⟩ hg
  exact fibre_iso hi g hg⟩
/- fullsubff -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro K _ C _ E _ A J F ⟨h₁, h₂, _⟩
  exact ⟨.ofFullyFaithful _⟩⟩
/- fullsubobj -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro K _ C _ E _ A J F X ⟨_, _, _, h⟩
  exact h ▸ ⟨X, rfl⟩⟩
/- fullsublift -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro K _ C _ E _ A J F _ h hF
  exact full_lift h F hF⟩
/- essimage -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro K _ C _ E _ A J F hA h
  subst hA
  obtain ⟨G, hG⟩ := full_lift h F (fun Y => ⟨Y, ⟨Iso.refl _⟩⟩)
  refine ⟨G, hG, ⟨fun X => ?_⟩⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hX : J.obj X ∈ Set.range J.obj := ⟨X, rfl⟩
  rw [h₄] at hX
  obtain ⟨Y, ⟨e⟩⟩ := hX
  exact ⟨Y, ⟨J.preimageIso (eqToIso (Functor.congr_obj hG Y) ≪≫ e)⟩⟩⟩

end GapCatJD43.Proofs
