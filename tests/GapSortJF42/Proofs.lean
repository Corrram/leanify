import GapSortJF42.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF42.Proofs
open GapSortJF42 Leanify.Types CategoryTheory

/- basicopenproduct -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro R _ A hA; intros; exact ⟨fun _ => hA, fun _ => ⟨fun _ => hA, fun _ _ => hA⟩⟩, by
  unfold claim0; intro R _ A hA a b D E F h w; obtain ⟨h1, h2, h3⟩ := h; rw [h1, h2, h3]; constructor
  · rintro ⟨G, x, hx, hm⟩; rw [ProjectiveSpectrum.basicOpen_mul] at hm; exact ⟨⟨G, x, hx, hm.1⟩, ⟨G, x, hx, hm.2⟩⟩
  · rintro ⟨⟨G, x, hx, hm⟩, ⟨G', x', hx', hm'⟩⟩
    refine ⟨G, x, hx, ?_⟩; rw [ProjectiveSpectrum.basicOpen_mul]; refine ⟨hm, ?_⟩
    have e : b ∉ w := by rw [← hx']; exact hm'
    rw [← hx] at e; exact e⟩
/- basicopenmember -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro R _ A hA; intros; exact ⟨fun _ => hA, fun _ _ => hA⟩, by
  unfold claim1; intro R _ A hA a I J D E F h; obtain ⟨h1, h2⟩ := h; rw [h1, h2]; constructor
  · rintro ⟨G, x, hx, hm⟩; exact ⟨⟨G, x, hx⟩, by rw [← hx]; exact hm⟩
  · rintro ⟨⟨G, x, hx⟩, hm⟩; exact ⟨G, x, hx, by rw [← hx] at hm; exact hm⟩⟩
/- zerolocusmember -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro R _ A hA; intros; exact ⟨fun _ => hA, fun _ _ => hA⟩, by
  unfold claim2; intros; rename_i h; obtain ⟨h1, h2⟩ := h; rw [h1, h2]; constructor
  · rintro ⟨G, x, hx, hm⟩; exact ⟨⟨G, x, hx⟩, by rw [← hx]; exact hm⟩
  · rintro ⟨⟨G, x, hx⟩, hm⟩; exact ⟨G, x, hx, by rw [← hx] at hm; exact hm⟩⟩
/- pointprime -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro R _ A hA; intros; exact hA, by
  unfold claim3; intros; rename_i h; obtain ⟨h1, h2⟩ := h; obtain ⟨G, x, rfl⟩ := (h1 _).1 h2
  have hp := x.isPrime
  refine ⟨⟨⟨x.asHomogeneousIdeal.toIdeal.toAddSubgroup, rfl⟩, Set.subset_univ _, fun s _ a ha => ⟨Ideal.mul_mem_left _ _ ha, Ideal.mul_mem_right _ _ ha⟩⟩, fun e => hp.ne_top (SetLike.coe_injective e), fun a _ b _ hab => hp.mem_or_mem hab⟩⟩
/- vanishing -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro R _ A hA; intros; exact ⟨fun _ => hA, fun _ _ => ⟨fun _ => hA, fun _ _ => hA⟩⟩, by
  unfold claim4; intro R _ A hA I J D E F h; obtain ⟨h1, h2, h3, h4⟩ := h
  have hs : ∀ G G' : JFNatGradingData A, G = G' := by
    rintro ⟨f, hf, g⟩ ⟨f', hf', g'⟩
    obtain rfl : f = f' := funext fun n => SetLike.coe_injective ((hf n).trans (hf' n).symm)
    obtain rfl : g = g' := by
      cases g; cases g'; congr 1; exact Subsingleton.elim _ _
    rfl
  constructor
  · intro h w hw; obtain ⟨G, x, rfl⟩ := (h1 _).1 (h2 w hw)
    refine (h4 _).2 ⟨G, x, rfl, fun j hj => ?_⟩
    obtain ⟨G', hj⟩ := (h3 j).1 (h j hj); obtain rfl := hs G G'
    exact (ProjectiveSpectrum.mem_vanishingIdeal _ _).1 hj x hw
  · intro h j hj; obtain ⟨G⟩ := hA; refine (h3 j).2 ⟨G, (ProjectiveSpectrum.mem_vanishingIdeal _ _).2 fun x hx => ?_⟩
    obtain ⟨G', x', e, hm⟩ := (h4 _).1 (h _ hx); show j ∈ (x.asHomogeneousIdeal.toIdeal : Set R); rw [← e]; exact hm hj⟩

end GapSortJF42.Proofs
