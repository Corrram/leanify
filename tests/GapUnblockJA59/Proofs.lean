import GapUnblockJA59.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA59.Proofs
open GapUnblockJA59 Leanify.Types

section
variable {W : Type} [Group W] {S : Set W}
/-- The Coxeter system of the definitions, with everything they say about it. -/
theorem system (h : JACoxeterGeneratorsOf S) : ∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W), (∀ s : S, cs.simple s = s) ∧
    (∀ w, JACoxeterLengthOf w S = cs.length w) ∧
    (∀ u, JACoxeterReducedOf S u → ∃ l : List S, l.map Subtype.val = u ∧ cs.IsReduced l) ∧
    (∀ u, JACoxeterReducedOf S u → ∃ l : List S, l.map Subtype.val = u ∧ JACoxeterLeftInvOf u S = cs.leftInvSeq l) ∧
    (∀ u, JACoxeterReducedOf S u → ∃ l : List S, l.map Subtype.val = u ∧ JACoxeterRightInvOf u S = cs.rightInvSeq l) :=
  ⟨_, _, h.choose_spec.choose_spec, fun _ => dite_eq_left h, fun _ ⟨_, t⟩ => t,
    fun _ ⟨_, l, hl, _⟩ => have t : _ ∧ _ := ⟨h, l, hl⟩; ⟨_, t.2.choose_spec, dite_eq_left t⟩,
    fun _ ⟨_, l, hl, _⟩ => have t : _ ∧ _ := ⟨h, l, hl⟩; ⟨_, t.2.choose_spec, dite_eq_left t⟩⟩
theorem word {M : CoxeterMatrix S} {cs : CoxeterSystem M W} (h : ∀ s : S, cs.simple s = s) (l : List S) : cs.wordProd l = (l.map Subtype.val).prod := by
  rw [CoxeterSystem.wordProd]; congr 1; exact List.map_congr_left fun s _ => h s
end

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro W _ S ⟨M, cs, h⟩ s hs
  have := cs.simple_sq ⟨s, hs⟩; rwa [h] at this⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro W _ S ⟨M, cs, h⟩ z
  have := cs.subgroup_closure_range_simple
  rw [show Set.range cs.simple = S from by ext x; exact ⟨by rintro ⟨i, rfl⟩; rw [h]; exact i.2, fun hx => ⟨⟨x, hx⟩, h _⟩⟩] at this
  refine iff_true_intro ?_; change z ∈ Subgroup.closure S; rw [this]; trivial⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; assumption, by
  unfold claim2; intro W _ S hS s hs
  obtain ⟨M, cs, h, hl, -⟩ := system hS
  refine (hl s).trans ?_; rw [show s = cs.simple ⟨s, hs⟩ from (h ⟨s, hs⟩).symm, cs.length_simple, Nat.cast_one]⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; repeat' first | assumption | intro _ | apply And.intro, by
  unfold claim3; intro W _ S hS v w k hk m hm n hn
  obtain ⟨M, cs, h, hl, -⟩ := system hS
  rw [hk.trans (hl v), hm.trans (hl w), hn.trans (hl _)]; exact_mod_cast cs.length_mul_le v w⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro W _ S _ s hs w; exact ⟨s, hs, isConj_iff.2 ⟨w, rfl⟩⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro W _ S ⟨M, cs, h⟩ t ⟨s, hs, hc⟩
  obtain ⟨w, rfl⟩ := isConj_iff.1 hc
  have := cs.simple_sq ⟨s, hs⟩; rw [h] at this; rw [conj_pow, this]; simp⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; assumption, by
  unfold claim6; rintro W _ S hS w u ⟨hu, rfl⟩
  obtain ⟨M, cs, h, hl, hr, -⟩ := system hS
  obtain ⟨l, rfl, hl'⟩ := hr u hu
  refine (hl _).trans ?_; rw [← word h, hl'.eq, List.length_map]⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; rintro W _ S h _ u _ ⟨⟨_, l, hl, _⟩, _⟩; exact ⟨h, l, hl⟩, by
  unfold claim7; rintro W _ S hS w u v ⟨hu, rfl⟩ hv
  obtain ⟨M, cs, h, -, -, hr, -⟩ := system hS
  obtain ⟨l, rfl, e⟩ := hr u hu
  rw [hv.trans e, ← word h, cs.prod_leftInvSeq]⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; rintro W _ S h _ u _ ⟨⟨_, l, hl, _⟩, _⟩; exact ⟨h, l, hl⟩, by
  unfold claim8; rintro W _ S hS w u v ⟨hu, rfl⟩ hv
  obtain ⟨M, cs, h, -, -, -, hr⟩ := system hS
  obtain ⟨l, rfl, e⟩ := hr u hu
  rw [hv.trans e, cs.length_rightInvSeq, List.length_map]⟩

end GapUnblockJA59.Proofs
