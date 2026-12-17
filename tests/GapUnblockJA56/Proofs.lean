import GapUnblockJA56.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA56.Proofs
open GapUnblockJA56 Leanify.Types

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

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; apply And.intro <;> assumption, by
  unfold claim0; intro K _ V _ _ S hS a ha f hf
  obtain ⟨P, C⟩ := chosen hS
  rw [C.coroot ha hf]; have := P.root_coroot_two ⟨a, ha⟩; rw [C.ok.1, C.ok.2.1] at this; exact this⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; repeat' first | assumption | intro _ | apply And.intro, by
  unfold claim1; intro K _ V _ _ S hS a ha f hf s hs x
  obtain ⟨P, C⟩ := chosen hS
  rw [C.refl ha hs, C.coroot ha hf, reflection_apply C.ok]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; repeat' first | assumption | intro _ | apply And.intro, by
  unfold claim2; intro K _ V _ _ S hS a ha b hb s hs
  obtain ⟨P, C⟩ := chosen hS
  rw [C.refl ha hs]; exact reflection_mem C.ok _ hb⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ V _ _ S hS a ha
  obtain ⟨P, C⟩ := chosen hS
  have := P.neg_mem_range_root_iff (x := a); rw [range_root C.ok] at this; exact this.2 ha⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ V _ _ S hS a
  obtain ⟨P, C⟩ := chosen hS
  have := C.ok.2.2.span_root_eq_top; rw [range_root C.ok] at this
  refine iff_true_intro ?_; change a ∈ Submodule.span K S; rw [this]; trivial⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; repeat' first | assumption | intro _ | apply And.intro, by
  unfold claim5; intro K _ V _ _ S hS a ha
  obtain ⟨P, C⟩ := chosen hS
  change _ ∈ JAWeylGroupOf (β := K) S; rw [C.weyl]
  exact ⟨_, P.reflection_mem_weylGroup ⟨a, ha⟩, funext fun x => C.refl ha (fun _ => rfl) x⟩⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; assumption, by
  unfold claim6; intro K _ V _ _ S hS w b hb hw
  obtain ⟨P, C⟩ := chosen hS
  change _ ∈ JAWeylGroupOf (β := K) S at hw; rw [C.weyl] at hw; obtain ⟨g, hg, rfl⟩ := hw
  have := P.weylGroup_apply_root ⟨g, hg⟩ ⟨b, hb⟩; rw [C.ok.2.1, C.ok.2.1] at this
  change g • b = _ at this; change g • b ∈ S; rw [this]; exact Subtype.prop _⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; repeat' first | assumption | intro _ | apply And.intro, by
  unfold claim7; intro K _ V _ _ S hS a ha
  obtain ⟨P, C⟩ := chosen hS
  change _ ∈ JADualRootSystemOf (β := K) S; rw [C.dual]
  exact ⟨⟨a, ha⟩, funext fun x => (C.coroot ha (fun _ => rfl) x).symm⟩⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; repeat' first | assumption | intro _ | apply And.intro, by
  unfold claim8; intro K _ V _ _ S hS a ha b hb s hs hc
  obtain ⟨P, C⟩ := chosen hS
  obtain ⟨z, hz⟩ := (C.cryst hc).exists_value ⟨b, hb⟩ ⟨a, ha⟩
  have e : P.coroot ⟨a, ha⟩ b = (z : K) := by
    have e := P.root_coroot'_eq_pairing ⟨a, ha⟩ ⟨b, hb⟩; rw [coroot_apply C.ok, C.ok.2.1, ← hz] at e; simpa using e
  rw [C.refl ha hs, reflection_apply C.ok, e]; exact AddSubgroup.mem_zmultiples_iff.2 ⟨-z, by simp [Int.cast_smul_eq_zsmul]⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro K _ V _ _ S hS a ha c hr hc
  obtain ⟨P, C⟩ := chosen hS
  have := hS.1
  have h0 : a ≠ 0 := by have := P.ne_zero ⟨a, ha⟩; rwa [C.ok.2.1] at this
  have := (C.red hr).eq_or_eq_neg ⟨c • a, hc⟩ ⟨a, ha⟩ (by
    rw [C.ok.2.1, C.ok.2.1]; intro h
    have := (LinearIndependent.pair_iff.1 h 1 (-c) (by simp)).1; exact one_ne_zero this)
  rw [C.ok.2.1, C.ok.2.1] at this
  rcases this with h | h
  · have : c = 1 := smul_left_injective K h0 (by simpa using h)
    simp [this]
  · have : c = -1 := smul_left_injective K h0 (by simpa using h)
    simp [this]⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro K _ V _ _ S hS W hW hi
  obtain ⟨P, C⟩ := chosen hS
  obtain ⟨U, rfl, hU⟩ := C.inv hW
  by_cases h : U = ⊥
  · left; intro b; rw [h]; simp
  · right; intro b
    rw [(C.irr hi).eq_top_of_invtSubmodule_reflection U (P.mem_invtRootSubmodule_iff.1 hU) h]; simp⟩

end GapUnblockJA56.Proofs
