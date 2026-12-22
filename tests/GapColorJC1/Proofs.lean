import GapColorJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapColorJC1.Proofs
open GapColorJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X K G c x y ⟨C, rfl⟩ h; exact C.valid h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X K G c k A hA ⟨C, rfl⟩; have e : A = {x | C x = k} := Set.ext hA; subst e; intro x hx y hy _ h; exact C.valid h (hx.trans hy.symm)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X K G c _; exact Setoid.isPartition_classes _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X K G c x A hA _; exact ⟨x, Set.ext hA⟩⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro X y z s t h; exact h, by
  unfold claim4; intro X G A B x h; rw [dite_eq_left h]; exact G.componentComplMk_mem h⟩

theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro X y z s t h a ha _; exact ⟨h, ha⟩, by
  unfold claim5; intro X G A B x hx y hy h; rw [dite_eq_left hx, dite_eq_left hy, G.componentComplMk_eq_of_adj hx hy h]⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro X y z s t h a; exact ⟨fun _ => h.1, fun _ _ _ => h.2⟩, by
  unfold claim6; intro X G A B x h C hC D hD hAB w hw; have h1 := (hD w).1 hw; rw [dite_eq_left h.2] at h1; rw [hC w, dite_eq_left h.1]; exact SimpleGraph.ComponentCompl.subset_hom (G.componentComplMk h.2) hAB h1⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X K G c H k x y ⟨rfl, h⟩; obtain ⟨_, h⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj x y).1 h; exact h⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro X K G c H k x y ⟨rfl, h⟩; exact SimpleGraph.EdgeLabeling.labelGraph_le _ h⟩

end GapColorJC1.Proofs
