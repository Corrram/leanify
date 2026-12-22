import GapPartBijJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapPartBijJC1.Proofs
open GapPartBijJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X Y f g x y ⟨rfl, h⟩; exact (PEquiv.eq_some_iff f).2 h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X Y f g rfl; exact (PEquiv.symm_symm f).symm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X Y f x z y ⟨h, h'⟩; exact PEquiv.inj f (Option.mem_def.2 h) (Option.mem_def.2 h')⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X Y f x y rfl; classical exact PEquiv.mem_single x y⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X Y f x z y w ⟨rfl, h⟩; classical exact ((PEquiv.mem_single_iff _ _ _ _).1 (Option.mem_def.2 h)).1⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X Y f x z y w ⟨rfl, h⟩; classical exact ((PEquiv.mem_single_iff _ _ _ _).1 (Option.mem_def.2 h)).2⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro X Y z s h t; exact h, by
  unfold claim6; rintro X Y f h hh x rfl; rw [dite_eq_left hh]; rfl⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X Y Z f g h x y z rfl ⟨h1, h2⟩; exact (PEquiv.trans_eq_some f g x z).2 ⟨y, h1, h2⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro X A f x y ⟨rfl, h⟩; exact ((PEquiv.ofSet_eq_some_iff).1 h).1.symm⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro X Y R _ _ f v x y ⟨rfl, h⟩; simp [PEquiv.toMatrix_apply, h]⟩

end GapPartBijJC1.Proofs
