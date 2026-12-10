import GapFinsuppMN1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFinsuppMN1.Proofs
open GapFinsuppMN1 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro X M _ z hz _ _ _; exact hz, by
  unfold claim0; intro X M _ f hf x S hS hx; obtain ⟨g, rfl⟩ := hf; have := (hS x).mp hx; simpa using this⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro X M _ z hz _ _ _; exact hz, by
  unfold claim1; intro X M _ f hf a c h hh; obtain ⟨g, rfl⟩ := hf; subst hh; rw [MNfsOf_fs]
  classical
  simp [Finsupp.coe_update]⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro X M _ z hz _ _; exact hz, by
  unfold claim2; intro X M _ f hf a h hh; obtain ⟨g, rfl⟩ := hf; subst hh; simp⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro X M _ z hz _ _ _ _; exact hz, by
  unfold claim3; intro X M _ f hf S x hx h hh; obtain ⟨g, rfl⟩ := hf; subst hh; simp [hx]⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro X M _ z hz _ _; exact ⟨hz, hz⟩, by
  unfold claim4; intro X M _ f hf S hS; obtain ⟨g, rfl⟩ := hf; ext q; simp [hS]; exact fun h => h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X M _ a c g hg; exact ⟨_, hg.symm⟩⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro X M _ z s t ht _; exact ht, by
  unfold claim6; intro X M _ a c g _ hg; subst hg; simp⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro X R _ z s _ t ht _; exact ht, by
  unfold claim7; intro X R _ a c hc g _ hg; subst hg; simp [Finsupp.prod, Finsupp.support_single, hc]⟩

theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intro X M _ z hz _ _ _ _ _; exact hz, by
  unfold claim8; intro X M _ f hf Y v hv h x hh; obtain ⟨g, rfl⟩ := hf; subst hh; simp [Finsupp.mapDomain_apply_of_injective hv]⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intro R _ V _ _ X s t a b hb _; exact hb, by
  unfold claim9; intro R _ V _ _ X v a u c _ hc; subst hc; simp⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro I M _ _ i a ha s hs; obtain ⟨-, rfl⟩ := ha; rw [hs]; simp only [fibreIndexOf, DFinsupp.single_eq_same]
  exact (famEquivOf I M).symm_apply_apply a⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro I M _ _ i a _ s hs; exact ⟨_, (funext hs).symm⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rfl⟩
theorem proof13 : obligation13 := ⟨by
  unfold meaningful13; classical
  intro I M _ _ z hz s t; refine ⟨fun _ => hz, fun ht _ _ => ?_⟩; obtain ⟨g, rfl⟩ := hz
  exact ⟨DFinsupp.erase s g, (funext fun w => by rw [ht w]; simp [famSectionOf]).symm⟩, by
  unfold claim13; classical
  intro I M _ _ s hs i t ht S hS hi; obtain ⟨g, rfl⟩ := hs
  have ht' : t = famSectionOf ⇑(DFinsupp.erase i g) := funext fun w => by rw [ht w]; simp [famSectionOf]
  subst ht'; have := (hS i).mp hi; simp at this⟩

theorem proof14 : obligation14 := ⟨by
  unfold meaningful14; intro I M _ _ z hz _ _; exact ⟨hz, hz⟩, by
  unfold claim14; intro I M _ _ s hs S hS; obtain ⟨g, rfl⟩ := hs; ext q; simp [hS]; exact fun h => h⟩
theorem proof15 : obligation15 := ⟨by
  unfold meaningful15; intro I M _ _ z hz _ _ _ _ _; exact hz, by
  unfold claim15; intro I M _ _ s hs i a ha t ht; obtain ⟨g, rfl⟩ := hs; obtain ⟨-, rfl⟩ := ha; rw [ht]; simp [fibreIndexOf]
  exact (famEquivOf I M).symm_apply_apply a⟩

theorem proof16 : obligation16 := ⟨by
  unfold meaningful16; intro I M _ _ z hz _ _ _ _ _; exact hz, by
  unfold claim16; intro I M _ _ s hs S i hi t ht; obtain ⟨g, rfl⟩ := hs; rw [ht]; simp [famSectionOf, hi]⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro I M _ T S U hU x hx j hj; obtain ⟨h1, -⟩ := (hU x).mp hx; subst hj; exact h1⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro I M _ T S U hU x hx; obtain ⟨-, h2⟩ := (hU x).mp hx
  have h2 : (famEquivOf I M).symm (famEquivOf I M x) ∈ T := h2
  simpa using h2⟩

end GapFinsuppMN1.Proofs
