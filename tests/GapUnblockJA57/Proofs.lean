import GapUnblockJA57.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA57.Proofs
open GapUnblockJA57 Leanify.Types

section
variable {V K : Type} [AddCommGroup V] [Field K] [Module K V] {S : Set V}
/-- The root pairing of the definitions, with everything they say about it. -/
theorem pairing (h : JARootSystemOf (β := K) S) : ∃ P : RootPairing S K V (Module.Dual K V), JARootPairingOf S P ∧
    (∀ a (ha : a ∈ S), JACorootOf (β := K) a S = P.coroot ⟨a, ha⟩) ∧ (∀ a (ha : a ∈ S), JARootReflectionOf (β := K) a S = P.reflection ⟨a, ha⟩) :=
  ⟨h.2.2.choose, h.2.2.choose_spec, fun _ ha => dite_eq_left (⟨h, ha⟩ : _ ∧ _), fun _ ha => dite_eq_left (⟨h, ha⟩ : _ ∧ _)⟩
theorem coroot_apply {P : RootPairing S K V (Module.Dual K V)} (hP : JARootPairingOf S P) (i : S) (x : V) : P.coroot' i x = P.coroot i x := by
  change P.toLinearMap x (P.coroot i) = _; rw [hP.1]; rfl
theorem reflection_apply {P : RootPairing S K V (Module.Dual K V)} (hP : JARootPairingOf S P) (i : S) (x : V) :
    P.reflection i x = x - P.coroot i x • (i : V) := by
  rw [P.reflection_apply, coroot_apply hP, hP.2.1]
theorem range_root {P : RootPairing S K V (Module.Dual K V)} (hP : JARootPairingOf S P) : Set.range P.root = S := by
  ext x; exact ⟨by rintro ⟨i, rfl⟩; rw [hP.2.1]; exact i.2, fun hx => ⟨⟨x, hx⟩, hP.2.1 _⟩⟩
theorem reflection_mem {P : RootPairing S K V (Module.Dual K V)} (hP : JARootPairingOf S P) (i : S) {x : V} (hx : x ∈ S) : P.reflection i x ∈ S := by
  have := P.mapsTo_reflection_root i (show x ∈ Set.range P.root by rwa [range_root hP]); rwa [range_root hP] at this
end

/-- The root pairing `P` is the one of the definitions. -/
structure Chosen {V K : Type} [AddCommGroup V] [Field K] [Module K V] (S : Set V) (P : RootPairing S K V (Module.Dual K V)) : Prop where
  ok : JARootPairingOf S P
  coroot : ∀ {a} (ha : a ∈ S) {f : V → K}, (∀ x, f x = JACorootOf (β := K) a S x) → ∀ x, f x = P.coroot ⟨a, ha⟩ x
  refl : ∀ {a} (ha : a ∈ S) {f : V → V}, (∀ x, f x = JARootReflectionOf (β := K) a S x) → ∀ x, f x = P.reflection ⟨a, ha⟩ x
  weyl : JAWeylGroupOf (β := K) S = {w | ∃ g ∈ P.weylGroup, w = fun x ↦ g • x}
  dual : JADualRootSystemOf (β := K) S = Set.range fun i ↦ ⇑(P.coroot i)
  cryst : JARootCrystOf (β := K) S → P.IsCrystallographic
  red : JARootReducedOf (β := K) S → P.IsReduced
  irr : JARootIrreducibleOf (β := K) S → P.IsIrreducible
  inv : ∀ {W}, JARootInvariantOf (β := K) S W → ∃ U : Submodule K V, (U : Set V) = W ∧ U ∈ P.invtRootSubmodule
theorem chosen' {V K : Type} [AddCommGroup V] [Field K] [Module K V] {S : Set V} (h : JARootSystemOf (β := K) S) : Chosen (K := K) S h.2.2.choose :=
  ⟨h.2.2.choose_spec, fun ha _ hf x => (hf x).trans (congrFun (dite_eq_left (⟨h, ha⟩ : _ ∧ _)) x),
    fun ha _ hf x => (hf x).trans (congrFun (dite_eq_left (⟨h, ha⟩ : _ ∧ _)) x), dite_eq_left h, dite_eq_left h, fun ⟨_, t⟩ => t, fun ⟨_, t⟩ => t,
    fun ⟨_, t⟩ => t, fun ⟨_, t⟩ => t⟩
theorem chosen {V K : Type} [AddCommGroup V] [Field K] [Module K V] {S : Set V} (h : JARootSystemOf (β := K) S) : ∃ P, Chosen (K := K) S P := ⟨_, chosen' h⟩

theorem rootForm {V K : Type} [AddCommGroup V] [Field K] [Module K V] {S : Set V} (h : JARootSystemOf (β := K) S) {B : V → V → K}
    (hB : ∀ x y, B x y = JARootFormOf (β := K) S x y) : ∃ P, Chosen (K := K) S P ∧ ∃ _ : Fintype S, ∀ x y, B x y = P.RootForm x y := by
  refine ⟨_, chosen' h, h.2.1.fintype, fun x y => ?_⟩
  exact (hB x y).trans (congrFun (congrFun (dite_eq_left h) x) y)

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; assumption, by
  unfold claim0; intro K _ V _ _ S hS B hB x y
  obtain ⟨P, C, _, h⟩ := rootForm hS hB
  rw [h, h]; exact P.rootForm_symmetric.eq x y⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; repeat' first | assumption | intro _ | apply And.intro, by
  unfold claim1; intro K _ V _ _ S hS B hB a ha s hs x y
  obtain ⟨P, C, _, h⟩ := rootForm hS hB
  rw [h, h, C.refl ha hs, C.refl ha hs, P.rootForm_reflection_reflection_apply]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; repeat' first | assumption | intro _ | apply And.intro, by
  unfold claim2; intro K _ V _ _ S hS B hB a ha f hf x
  obtain ⟨P, C, _, h⟩ := rootForm hS hB
  have e := DFunLike.congr_fun (P.rootForm_self_smul_coroot ⟨a, ha⟩) x
  rw [C.ok.2.1] at e
  have e' : P.toLinearMap x (P.Polarization a) = P.RootForm x a := (P.toLinearMap_apply_apply_Polarization a x).trans (P.rootForm_symmetric.eq a x)
  rw [C.ok.1] at e'; change (P.Polarization a) x = _ at e'
  rw [h, h, C.coroot ha hf]
  have s : P.RootForm x a = P.RootForm a x := P.rootForm_symmetric.eq x a
  have e2 : P.RootForm a a * P.coroot ⟨a, ha⟩ x = 2 * (P.Polarization a) x := by simpa only [LinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] using e
  rw [e2, e', s]⟩

end GapUnblockJA57.Proofs
