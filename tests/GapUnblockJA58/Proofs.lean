import GapUnblockJA58.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA58.Proofs
open GapUnblockJA58 Leanify.Types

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

theorem based {V K : Type} [AddCommGroup V] [Field K] [Module K V] {S D : Set V} (h : JARootSystemOf (β := K) S) (hD : JARootBaseOf (β := K) S D) :
    ∃ P, Chosen (K := K) S P ∧ ∃ b : P.Base, Subtype.val '' (b.support : Set S) = D ∧
      (∀ a (ha : a ∈ S), JARootHeightOf (β := K) a D S = (haveI := h.1; (b.height ⟨a, ha⟩ : ℝ))) ∧
      ∀ i, (haveI := h.1; b.IsPos i) → JARootPosOf (β := K) D S i := by
  obtain ⟨h', b, hb⟩ := hD
  refine ⟨_, chosen' h, b, hb, fun a ha => ?_, fun i hi => ⟨h, b, hb, i, rfl, hi⟩⟩
  have hh : JARootBaseAtOf (β := K) a D S := ⟨h, b, hb, ha⟩
  refine (dite_eq_left hh).trans ?_
  have e : hh.choose_spec.choose = b := by
    have e1 := hh.choose_spec.choose_spec.1.trans hb.symm
    have e2 := Finset.coe_injective (Subtype.val_injective.image_injective e1)
    generalize hh.choose_spec.choose = c at e2
    cases c; cases b; cases e2; rfl
  rw [e]
theorem simple_mem {V K : Type} [AddCommGroup V] [Field K] [Module K V] {S D : Set V} (hD : JARootBaseOf (β := K) S D) {a : V} (ha : a ∈ D) : a ∈ S := by
  obtain ⟨_, b, rfl⟩ := hD; obtain ⟨i, -, rfl⟩ := ha; exact i.2

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro K _ V _ _ S hS D hD a ha; obtain ⟨h, b, hb⟩ := hD; exact ⟨h, b, hb, simple_mem ⟨h, b, hb⟩ ha⟩, by
  unfold claim0; intro K _ V _ _ S hS D hD a ha
  obtain ⟨P, C, b, hb, hh, -⟩ := based hS hD
  have := hS.1
  refine (hh a (simple_mem hD ha)).trans ?_
  rw [b.height_one_of_mem_support, Int.cast_one]
  rw [← hb] at ha; obtain ⟨i, hi, rfl⟩ := ha; exact hi⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro K _ V _ _ S hS D ⟨h, b, hb⟩ x hx y hy _
  exact ⟨⟨h, b, hb, hx⟩, fun _ _ => ⟨⟨h, b, hb, hy.1⟩, fun _ _ => ⟨h, b, hb, hy.2⟩⟩⟩, by
  unfold claim1; intro K _ V _ _ S hS D hD x hx y hy a ha b hb c hc
  obtain ⟨P, C, B, -, hh, -⟩ := based hS hD
  have := hS.1
  have ha := ha.trans (hh x hx); have hb := hb.trans (hh y hy.1); have hc := hc.trans (hh _ hy.2)
  rw [ha, hb, hc, B.height_add (i := ⟨x, hx⟩) (j := ⟨y, hy.1⟩) (k := ⟨_, hy.2⟩) (by rw [C.ok.2.1, C.ok.2.1, C.ok.2.1]), Int.cast_add]⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ V _ _ S hS D hD a ha
  obtain ⟨P, C, b, -, -, hp⟩ := based hS hD
  have := hS.1
  rcases RootPairing.Base.IsPos.or_neg (b := b) ⟨a, ha⟩ with h | h
  · exact .inl (hp _ h)
  · right; have := hp _ h
    have e : ((P.reflectionPerm ⟨a, ha⟩ ⟨a, ha⟩ : S) : V) = -a := by rw [← C.ok.2.1, P.root_reflectionPerm, P.reflection_apply_self, C.ok.2.1]
    rw [← e]; exact this⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro K _ V _ _ S hS D hD a ha _ _ _ _; exact ⟨hS, simple_mem hD ha⟩, by
  unfold claim3; intro K _ V _ _ S hS D hD x hx y hy s hs hc
  obtain ⟨P, C, b, hb, -, -⟩ := based hS hD
  have := hS.1; have := hS.2.1.to_subtype; have := C.cryst hc
  have hx' := simple_mem hD hx; have hy' := simple_mem hD hy.1
  have mx : (⟨x, hx'⟩ : S) ∈ b.support := by rw [← hb] at hx; obtain ⟨i, hi, rfl⟩ := hx; exact hi
  have my : (⟨y, hy'⟩ : S) ∈ b.support := by rw [← hb] at hy; obtain ⟨⟨i, hi, rfl⟩, -⟩ := hy; exact hi
  have h := b.cartanMatrix_mem_of_ne (i := ⟨_, my⟩) (j := ⟨_, mx⟩) (by simpa [Subtype.ext_iff] using fun e => hy.2 e.symm)
  have e : P.coroot ⟨x, hx'⟩ y = ((b.cartanMatrix ⟨_, my⟩ ⟨_, mx⟩ : ℤ) : K) := by
    have e := P.root_coroot'_eq_pairing ⟨x, hx'⟩ ⟨y, hy'⟩; rw [coroot_apply C.ok, C.ok.2.1, ← P.algebraMap_pairingIn ℤ] at e; exact e
  rw [C.refl hx' hs, reflection_apply C.ok, e]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h <;> rw [h]
  · right; push_cast; rw [neg_smul, sub_neg_eq_add]
  · left; right; push_cast; rw [neg_smul, sub_neg_eq_add]
  · left; left; right; simp
  · left; left; left; simp⟩

end GapUnblockJA58.Proofs
