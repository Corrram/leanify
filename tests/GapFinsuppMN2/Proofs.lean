import GapFinsuppMN2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFinsuppMN2.Proofs
open GapFinsuppMN2 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro I M _ _ N _ s t ht a; exact ⟨fun _ => ht, fun _ _ => ht⟩, by
  unfold claim0; intro I M _ _ N _ g s _ S hS hS0; subst hS0; classical
  have h0 : MNdfOf s = 0 := DFinsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun i hi => ((hS i).mpr hi) trivial)
  rw [h0, DFinsupp.sum_zero_index]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro I M _ _ N _ s t ht a; exact ⟨fun _ => ht, fun _ _ => ht⟩, by
  unfold claim1; intro I M _ _ N _ g s _ S hS hS0; subst hS0; classical
  have h0 : MNdfOf s = 0 := DFinsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun i hi => ((hS i).mpr hi) trivial)
  rw [h0, DFinsupp.prod_zero_index]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X M _ S f x hx ⟨g, hg, hs⟩; subst hg; exact Finsupp.notMem_support_iff.mp fun h => hx (hs h)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X M _ S f ⟨g, hg, _⟩; exact ⟨g, hg⟩⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro I M _ z hz _ _ _; exact hz, by
  unfold claim4; intro I M _ A hA i m hm; obtain ⟨𝒜, h𝒜, ⟨d⟩⟩ := hA
  have hA' : A = fun j => (𝒜 j : Set M) := funext fun j => (h𝒜 j).symm
  subst hA'; classical
  change MNdecompCompOf m i (fun j => (𝒜 j : Set M)) = m
  rw [@MNdecompCompOf_eq I M _ _ 𝒜 d m i]; exact @DirectSum.decompose_of_mem_same _ _ _ _ _ _ _ 𝒜 d m i hm⟩

end GapFinsuppMN2.Proofs
