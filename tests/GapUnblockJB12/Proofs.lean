import GapUnblockJB12.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB12.Proofs
open GapUnblockJB12 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro Y _ X _ T _ _ _ f g h t x _ _ ⟨φ, ψ, rfl, rfl, H⟩; exact H.semiconj t x⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro Y _ X _ T _ _ _ f g h _ _ ⟨φ, ψ, hf, hg, H⟩; exact ⟨φ, ψ, hf, hg, h, H⟩⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; exact fun X _ T _ _ _ _ _ z s t h _ => h, by
  unfold claim2; rintro X _ T _ _ _ _ _ f x A ⟨g, rfl⟩ hA; rw [hA]; exact ⟨0, le_rfl, g.map_zero_apply x⟩⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; exact fun X _ T _ _ _ z s t a h => ⟨inferInstance, h⟩, by
  unfold claim3; rintro X _ T _ _ _ f g t x ⟨φ, rfl⟩ hg; subst hg
  exact (φ.map_add (-t) t x).symm.trans (by rw [neg_add_cancel]; exact φ.map_zero_apply x)⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; exact fun X y hy z hz s _ t a => ⟨hy, z, hz⟩, by
  unfold claim4; intro X A hA x hx y hy p hp; rw [hp, hp, dite_eq_left ⟨hA, x, hx⟩]
  simp [PMF.uniformOfFinset_apply, hx, hy]⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; exact fun X m _ x hx h => by subst h; simp at hx, by
  unfold claim5; intro X m p x hx hp
  have h : m ≠ 0 := fun h => by subst h; simp at hx
  rw [hp, dite_eq_left h]; refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  classical
  exact (PMF.mem_support_iff _ _).1 (by rw [PMF.support_ofMultiset]; simpa using hx)⟩
theorem pos_of {X : Type} {p : X → ℝ} {q : PMF X} (hq : ∀ x, (q x).toReal = p x) {a : X} (ha : ¬ p a = 0) : a ∈ q.support :=
  (PMF.mem_support_iff _ _).2 fun h => ha (by rw [← hq, h]; rfl)
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; exact fun X y ⟨q, hq⟩ z s hs _ _ => ⟨q, hq, s, hs.1, pos_of hq hs.2⟩, by
  unfold claim6; rintro X p ⟨r, hr⟩ A a ha q hq x hx
  have h : ∃ q : PMF X, (∀ x, (q x).toReal = p x) ∧ ∃ a ∈ A, a ∈ q.support := ⟨r, hr, a, ha.1, pos_of hr ha.2⟩
  rw [hq, dite_eq_left h, PMF.filter_apply_eq_zero_of_notMem _ hx]; rfl⟩
theorem tsum_one_ne {X : Type} [Nonempty X] [Finite X] {f : X → ENNReal} (hf : ∀ b, f b = ENNReal.ofReal 1) :
    tsum f ≠ 0 ∧ tsum f ≠ ⊤ := by
  have := Fintype.ofFinite X
  obtain rfl : f = fun _ => 1 := funext fun b => by rw [hf b, ENNReal.ofReal_one]
  simp [tsum_fintype]
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; exact fun X _ _ y => ⟨fun _ => zero_le_one, fun h => ⟨tsum_one_ne h, Set.finite_univ, Set.univ_nonempty⟩⟩, by
  unfold claim7; intro X _ _ f hf
  rw [dite_eq_left (tsum_one_ne hf), dite_eq_left ⟨Set.finite_univ, Set.univ_nonempty⟩]
  have := Fintype.ofFinite X
  ext x; obtain rfl : f = fun _ => 1 := funext fun b => by rw [hf b, ENNReal.ofReal_one]
  simp [PMF.normalize_apply, PMF.uniformOfFinset_apply, tsum_fintype]⟩

end GapUnblockJB12.Proofs
