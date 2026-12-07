import GapVerbs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapVerbs.Proofs
open GapVerbs Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ a; exact (Commute.refl a).inv_right⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro M _ a b h; exact h.symm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro M _ a b; exact dvd_mul_right a b⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ a b h; exact Dvd.dvd.mul_right h b |>.trans (by rw [pow_two])⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ a; exact dvd_zero a⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X Y f A; exact Set.mapsTo_image f A⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X Y f A B h p hp; exact h hp⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X Y f g A h a ha; exact h ha⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ A hA; exact hA.compl⟩
end GapVerbs.Proofs
