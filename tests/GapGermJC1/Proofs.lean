import GapGermJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapGermJC1.Proofs
open GapGermJC1 Leanify.Types

-- g5eq
theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro X Y F hF f g; exact ⟨hF, hF⟩, by
  unfold claim0; rintro X Y _ ⟨F, rfl⟩ f g h; have jf : ∀ {X : Type} (F : Filter X), JCFilterOf F.sets = F := fun F => by
    have h : ∃ G : Filter _, G.sets = F.sets := ⟨F, rfl⟩
    unfold JCFilterOf; rw [dite_eq_left h]; exact Filter.filter_eq h.choose_spec
  rw [jf] at h; exact ⟨_, Filter.Germ.coe_eq.1 (eq_of_heq (Sigma.mk.inj h).2), fun x hx => hx⟩⟩

-- g5const
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro X Y F hF g hg h y; exact hF, by
  unfold claim1; rintro X Y _ - ⟨F, g⟩ rfl h; have jf : ∀ {X : Type} (F : Filter X), JCFilterOf F.sets = F := fun F => by
    have h : ∃ G : Filter _, G.sets = F.sets := ⟨F, rfl⟩
    unfold JCFilterOf; rw [dite_eq_left h]; exact Filter.filter_eq h.choose_spec
  rw [jf]; induction g using Filter.Germ.inductionOn with | _ f => obtain ⟨b, hb⟩ := h; exact ⟨b, by rw [Filter.Germ.coe_eq.2 hb]; rfl⟩⟩

-- g5tendsto
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro X Y F hF G hG B f g; exact hF, by
  unfold claim2; rintro X Y _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ B f _ rfl ⟨⟨G1, hG, h⟩, hB⟩; have jf : ∀ {X : Type} (F : Filter X), JCFilterOf F.sets = F := fun F => by
    have h : ∃ G : Filter _, G.sets = F.sets := ⟨F, rfl⟩
    unfold JCFilterOf; rw [dite_eq_left h]; exact Filter.filter_eq h.choose_spec
  have k : Filter.Tendsto f (JCFilterOf F.sets) G1 := h; rw [jf, Filter.filter_eq hG] at k; exact k hB⟩

-- g5lift
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro X Y F hF B f g; exact hF, by
  unfold claim3; rintro X Y _ ⟨F, rfl⟩ B f _ rfl; have jf : ∀ {X : Type} (F : Filter X), JCFilterOf F.sets = F := fun F => by
    have h : ∃ G : Filter _, G.sets = F.sets := ⟨F, rfl⟩
    unfold JCFilterOf; rw [dite_eq_left h]; exact Filter.filter_eq h.choose_spec
  change (∀ᶠ x in JCFilterOf F.sets, f x ∈ B) ↔ _; rw [jf]; rfl⟩

-- g5map
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro X Y Z F hF f h g hg; exact ⟨hF, fun _ => hF⟩, by
  unfold claim4; rintro X Y Z _ ⟨F, rfl⟩ f h _ - rfl; rfl⟩

-- g5value
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro X _ Y f x F hF g
  have h : (nhds x).sets = F := by ext A; rw [hF A]; change A ∈ nhds x ↔ A ∈ nhdsSet {x}; rw [nhdsSet_singleton]
  refine ⟨⟨_, h⟩, ?_⟩; subst h; rintro rfl; have jf : ∀ {X : Type} (F : Filter X), JCFilterOf F.sets = F := fun F => by
    have h : ∃ G : Filter _, G.sets = F.sets := ⟨F, rfl⟩
    unfold JCFilterOf; rw [dite_eq_left h]; exact Filter.filter_eq h.choose_spec
  exact jf _, by
  unfold claim5; intro X _ Y f x F hF g
  have h : (nhds x).sets = F := by ext A; rw [hF A]; change A ∈ nhds x ↔ A ∈ nhdsSet {x}; rw [nhdsSet_singleton]
  subst h; rintro rfl; have jf : ∀ {X : Type} (F : Filter X), JCFilterOf F.sets = F := fun F => by
    have h : ∃ G : Filter _, G.sets = F.sets := ⟨F, rfl⟩
    unfold JCFilterOf; rw [dite_eq_left h]; exact Filter.filter_eq h.choose_spec

  have key : ∀ (G : Filter X) (h : G = nhds x), (h ▸ (↑f : G.Germ Y) : (nhds x).Germ Y).value = f x := by rintro _ rfl; rfl
  rw [dite_eq_left (jf _)]; exact key _ (jf _)⟩

end GapGermJC1.Proofs
