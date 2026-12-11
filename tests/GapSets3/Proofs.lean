import GapSets3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSets3.Proofs
open GapSets3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y f hf x y; exact hf x y⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ Y f; exact Function.IsConst.of_subsingleton_domain f⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y f hf; exact Filter.tendstoCofinite_of_injective hf⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ Y f; exact Filter.tendstoCofinite_of_finite (f := f)⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X Y _ f hf b; exact Northcott.finite_le (self := hf) b⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X Y f g A h; exact h.injOn⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X Y f g B h; exact h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X Y f g B C ⟨h, hC⟩; exact h.mono hC⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X Y f g A B h; exact h.symm⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X Y f g A B h; exact h.1⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X Y f A B hB x hx; have h := (hB (f x)).1 hx; exact h rfl⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X Y _ f A a h; exact IsMinOn.isExtr (isMinOn_iff.2 h)⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X Y _ f A a h; exact IsMaxOn.isExtr (isMaxOn_iff.2 h)⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X R S hS a b h
  obtain ⟨c, h1, h2⟩ := (hS a b).1 h
  exact (hS b a).2 (show ∃ c', R b c' ∧ R a c' from ⟨c, h2, h1⟩)⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X R h s; exact show ∃ c, R s c ∧ R s c from ⟨s, h s, h s⟩⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X Y f g R hR x; exact (hR (f x) (g x)).2 (Function.Coequalizer.Rel.intro x)⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ x y h; exact Encodable.encode_injective (by exact_mod_cast h)⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; rintro X _ n ⟨⟨k, rfl⟩, h0⟩
  have hk : (0 : ℤ) ≤ k := by exact_mod_cast h0
  lift k to ℕ using hk
  show ((Encodable.encode (Denumerable.ofNat X ⌊((k : ℤ) : ℝ)⌋₊) : ℕ) : ℝ) = ((k : ℤ) : ℝ)
  rw [Int.cast_natCast, Nat.floor_natCast, Denumerable.encode_ofNat]⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X a b s hs; classical
  rw [hs]
  exact Equiv.swap_apply_left a b⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X a b s hs; classical
  rw [hs]
  exact Equiv.swap_apply_right a b⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro X Y f g A h hh x hx; classical
  rw [hh]
  exact Set.piecewise_eq_of_mem A f g hx⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro X Y f g A h hh x hx; classical
  rw [hh]
  exact Set.piecewise_eq_of_notMem A f g hx⟩

end GapSets3.Proofs
