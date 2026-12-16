import GapCatJD18.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD18.Proofs
open GapCatJD18 Leanify.Types CategoryTheory

theorem arrow_eq {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf C) = ⟨X, Y, g⟩) : f = g := by
  simpa using h
theorem fibre_functor {C E : Type} [Leanify.Types.SmallCategory C] [PreGaloisCategory C] [TypeFamilyOf C E] [VDFunctorFamilyOf C E] [JDFiberFunctorOf C E] :
    ∃ G : C ⥤ FintypeCat.{0}, Nonempty (PreGaloisCategory.FiberFunctor G) ∧ ∀ X : C, Nonempty (G.obj X ≃ famOf C E X) := by
  obtain ⟨G, ⟨e⟩, h⟩ := JDFiberFunctorOf.exists_fiber (C := C) (E := E)
  exact ⟨G, h, fun X => ⟨(e.app X).toEquiv⟩⟩
/- actmul -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ G _ X Y r s f g h ⟨A, hA, e⟩
  subst hA
  have e' : ∀ g, r g = A.ρ g := fun g => arrow_eq (e g)
  rw [e', e', e', map_mul]
  rfl⟩
/- actone -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ G _ X Y r s f ⟨A, hA, e⟩
  subst hA
  have e' : ∀ g, r g = A.ρ g := fun g => arrow_eq (e g)
  rw [e', map_one]
  rfl⟩
/- acttriv -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ G _ X Y r s f h
  exact ⟨Action.trivial G X, rfl, fun g => by subst h; rfl⟩⟩
/- actinter -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ G _ X Y r s f g ⟨_, _, _, _, h⟩
  simpa using h g⟩
/- subinv -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ S ⟨_, T, hT⟩ X Y f A h
  have h1 : f ∈ T.arrows X Y := (hT X Y f).1 h
  exact ⟨f ≫ Groupoid.inv f, (hT X X _).2 (T.mul h1 (T.inv h1))⟩⟩
/- subnormal -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ S _ X Y f A ⟨h, T, hT, hn⟩
  exact ⟨h, T, hT, hn.toIsWide⟩⟩
/- subwide -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro G _ S _ X Y f A ⟨_, T, hT, hw⟩
  exact (hT X X _).2 (hw.wide X)⟩
/- subfull -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro G _ S _ X Y f A
  exact ⟨fun _ _ => ⟨trivial, trivial⟩, Subgroupoid.full A, fun _ _ _ => Iff.rfl⟩⟩
/- subfullobjs -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro G _ S _ X Y f A h
  ext c
  constructor
  · rintro ⟨g, hg⟩
    exact ((h ⟨c, c, g⟩).1 hg).1
  · intro hc
    exact ⟨𝟙 c, (h ⟨c, c, 𝟙 c⟩).2 ⟨hc, hc⟩⟩⟩
/- fibrefinite -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro C _ _ E _ _ _ X
  obtain ⟨G, _, h⟩ := fibre_functor (C := C) (E := E)
  obtain ⟨e⟩ := h X
  have : Finite (famOf C E X) := Finite.of_equiv _ e
  refine (Set.finite_range (VDIn (E := E) X)).subset ?_
  rintro x ⟨_, rfl⟩
  exact ⟨_, VDIn_self x⟩⟩
/- fibreinitial -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro C _ _ E _ _ _ X hX
  obtain ⟨G, ⟨hG⟩, h⟩ := fibre_functor (C := C) (E := E)
  obtain ⟨e⟩ := h X
  have : IsEmpty (G.obj X) := (PreGaloisCategory.initial_iff_fiber_empty G X).1 hX
  refine Set.ext fun x => ⟨?_, fun hx => ((hx : ¬True) trivial).elim⟩
  rintro ⟨_, rfl⟩
  exact (IsEmpty.false (e.symm (famEquivOf C E x).2)).elim⟩

end GapCatJD18.Proofs
