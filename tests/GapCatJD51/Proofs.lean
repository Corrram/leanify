import GapCatJD51.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD51.Proofs
open GapCatJD51 Leanify.Types CategoryTheory

theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
section
variable {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {F : UFunctorOf C D}
theorem saObj {X : D} (P Q : StructuredArrow X F) (h : P.right = Q.right) (hh : (⟨_, _, P.hom⟩ : ArrowsOf D) = ⟨_, _, Q.hom⟩) : P = Q := by
  obtain ⟨⟨⟨⟩⟩, r, p⟩ := P; obtain ⟨⟨⟨⟩⟩, s, q⟩ := Q
  subst h; have := arrEq hh; subst this; rfl
theorem caObj {X : D} (P Q : CostructuredArrow F X) (h : P.left = Q.left) (hh : (⟨_, _, P.hom⟩ : ArrowsOf D) = ⟨_, _, Q.hom⟩) : P = Q := by
  obtain ⟨r, ⟨⟨⟩⟩, p⟩ := P; obtain ⟨s, ⟨⟨⟩⟩, q⟩ := Q
  subst h; have := arrEq hh; subst this; rfl
theorem saFun {A : Type} [Leanify.Types.SmallCategory A] {X : D} (S T : A ⥤ StructuredArrow X F) (h : S ⋙ StructuredArrow.proj X F = T ⋙ StructuredArrow.proj X F)
    (hh : ∀ a, (⟨_, _, (S.obj a).hom⟩ : ArrowsOf D) = ⟨_, _, (T.obj a).hom⟩) : S = T :=
  CategoryTheory.Functor.ext (fun a => saObj _ _ (Functor.congr_obj h a) (hh a)) fun a b f => by
    apply (StructuredArrow.proj X F).map_injective
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]; exact Functor.congr_hom h f
theorem caFun {A : Type} [Leanify.Types.SmallCategory A] {X : D} (S T : A ⥤ CostructuredArrow F X) (h : S ⋙ CostructuredArrow.proj F X = T ⋙ CostructuredArrow.proj F X)
    (hh : ∀ a, (⟨_, _, (S.obj a).hom⟩ : ArrowsOf D) = ⟨_, _, (T.obj a).hom⟩) : S = T :=
  CategoryTheory.Functor.ext (fun a => caObj _ _ (Functor.congr_obj h a) (hh a)) fun a b f => by
    apply (CostructuredArrow.proj F X).map_injective
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]; exact Functor.congr_hom h f
theorem saMap {X Y : D} {f : X ⟶ Y} {T : UFunctorOf (StructuredArrow Y F) (StructuredArrow X F)} (h : JDSAMapOf (C := C) (D := D) f T) : T = StructuredArrow.map f := by
  obtain ⟨g, hg, _, ht, hh⟩ := h
  have := arrEq hg; subst this
  exact saFun _ _ ht fun a => (hh a).trans rfl
theorem caMap {X Y : D} {f : X ⟶ Y} {T : UFunctorOf (CostructuredArrow F X) (CostructuredArrow F Y)} (h : JDCAMapOf (C := C) (D := D) f T) : T = CostructuredArrow.map f := by
  obtain ⟨g, hg, _, ht, hh⟩ := h
  have := arrEq hg; subst this
  exact caFun _ _ ht fun a => (hh a).trans rfl
theorem samapiso {X Y : D} (f : X ⟶ Y) [IsIso f] (T : UFunctorOf (StructuredArrow Y F) (StructuredArrow X F)) (h : JDSAMapOf (C := C) (D := D) f T) : T.IsEquivalence := by
  rw [saMap h]; exact (StructuredArrow.mapIso (T := F) (asIso f).symm).isEquivalence_functor
theorem samapfaith {X Y : D} (f : X ⟶ Y) (T : UFunctorOf (StructuredArrow Y F) (StructuredArrow X F)) (h : JDSAMapOf (C := C) (D := D) f T) : T.Faithful := by
  rw [saMap h]; exact ⟨fun {a b p q} h => StructuredArrow.ext _ _ (congrArg (fun k => k.right) h)⟩
theorem samapfull {X Y : D} (f : X ⟶ Y) [Epi f] (T : UFunctorOf (StructuredArrow Y F) (StructuredArrow X F)) (h : JDSAMapOf (C := C) (D := D) f T) : T.Full := by
  rw [saMap h]; exact ⟨fun {a b} p => ⟨StructuredArrow.homMk p.right (by rw [← cancel_epi f]; simpa using StructuredArrow.w p), by ext; rfl⟩⟩
theorem camapiso {X Y : D} (f : X ⟶ Y) [IsIso f] (T : UFunctorOf (CostructuredArrow F X) (CostructuredArrow F Y)) (h : JDCAMapOf (C := C) (D := D) f T) : T.IsEquivalence := by
  rw [caMap h]; exact (CostructuredArrow.mapIso (S := F) (asIso f)).isEquivalence_functor
theorem camapfaith {X Y : D} (f : X ⟶ Y) (T : UFunctorOf (CostructuredArrow F X) (CostructuredArrow F Y)) (h : JDCAMapOf (C := C) (D := D) f T) : T.Faithful := by
  rw [caMap h]; exact ⟨fun {a b p q} h => CostructuredArrow.ext _ _ (congrArg (fun k => k.left) h)⟩
theorem camapfull {X Y : D} (f : X ⟶ Y) [Mono f] (T : UFunctorOf (CostructuredArrow F X) (CostructuredArrow F Y)) (h : JDCAMapOf (C := C) (D := D) f T) : T.Full := by
  rw [caMap h]; exact ⟨fun {a b} p => ⟨CostructuredArrow.homMk p.left (by rw [← cancel_mono f]; simpa using CostructuredArrow.w p), by ext; rfl⟩⟩
end
/- samapiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D _ C _ F X Y f T h _
  exact samapiso (C := C) f T h⟩
/- samapfaithful -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D _ C _ F X Y f T h
  exact samapfaith (C := C) f T h⟩
/- samapmono -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D _ C _ F X Y f T h _
  exact samapfull (C := C) f T h⟩
/- samapstr -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro D _ C _ F X Y f T P W u h hu
  cases hu
  rw [saMap (C := C) h]
  rfl⟩

end GapCatJD51.Proofs
