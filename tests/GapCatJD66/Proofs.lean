import GapCatJD66.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD66.Proofs
open GapCatJD66 Leanify.Types CategoryTheory

theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
section
variable {C : Type} [Leanify.Types.SmallCategory C] {X Y : C}
theorem pullEq [Limits.HasPullbacks C] (f : X ⟶ Y) : JDMonoPullOf (C := C) f (Set.univ : Set (MonoOver Y)) (Set.univ : Set (MonoOver X)) = MonoOver.pullback f := by
  rw [JDMonoPullOf, dite_eq_left ⟨rfl, rfl⟩]; rfl
theorem mapEq (f : X ⟶ Y) [Mono f] : JDMonoMapOf (C := C) f (Set.univ : Set (MonoOver X)) (Set.univ : Set (MonoOver Y)) = MonoOver.map f := by
  rw [JDMonoMapOf, dite_eq_left ⟨rfl, rfl, inferInstance⟩]; rfl
theorem exEq [Limits.HasImages C] (f : X ⟶ Y) : JDMonoExistsOf (C := C) f (Set.univ : Set (MonoOver X)) (Set.univ : Set (MonoOver Y)) = MonoOver.exists f := by
  rw [JDMonoExistsOf, dite_eq_left ⟨rfl, rfl⟩]; rfl
end
/- monoadj -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro C _ _ X Y f S T _; exact ⟨⟨rfl, rfl, inferInstance⟩, fun _ => ⟨rfl, rfl⟩⟩, by
  unfold claim0
  intro C _ _ X Y f S T hf hS hT
  have hS : S = MonoOver.map f := hS.trans (mapEq f)
  have hT : T = MonoOver.pullback f := hT.trans (pullEq f)
  subst hS hT
  exact ⟨MonoOver.mapPullbackAdj f⟩⟩
/- monoff -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro C _ _ X Y f S T _; exact ⟨⟨rfl, rfl, inferInstance⟩, fun _ => ⟨rfl, rfl⟩⟩, by
  unfold claim1
  intro C _ _ X Y f S T hf hS hT
  have hS : S = MonoOver.map f := hS.trans (mapEq f)
  have hT : T = MonoOver.pullback f := hT.trans (pullEq f)
  subst hS hT
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩⟩
/- monoself -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro C _ _ X Y f S T _; exact ⟨⟨rfl, rfl, inferInstance⟩, fun _ => ⟨rfl, rfl⟩⟩, by
  unfold claim2
  intro C _ _ X Y f S T hf hS hT
  have hS : S = MonoOver.map f := hS.trans (mapEq f)
  have hT : T = MonoOver.pullback f := hT.trans (pullEq f)
  subst hS hT
  exact ⟨(MonoOver.pullbackMapSelf f).symm⟩⟩

end GapCatJD66.Proofs
