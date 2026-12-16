import GapNucleusJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapNucleusJC1.Proofs
open GapNucleusJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; rintro X C hC z _; exact hC, by
  unfold claim0; intro X s hs A hA; rw [dite_eq_left hs]; have h := hs.choose_spec; refine (FilterBasis.mem_filter_iff _).2 ⟨A, ?_, subset_rfl⟩; show A ∈ hs.choose.sets; rw [h]; exact hA⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro X C hC; exact hC, by
  unfold claim1; intro X s hs; rw [dite_eq_left hs]; have h := hs.choose_spec; congr 1; conv_rhs => rw [← h]
  exact (FilterBasis.generate _).symm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X s ⟨F, rfl⟩; exact ⟨F.asBasis, rfl⟩⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; assumption, by
  unfold claim3; intro X _ Y _ u l x h; rw [dite_eq_left h]; exact congrArg u (le_antisymm (h.l_u_le _) (h.monotone_l (h.le_u_l x)))⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; assumption, by
  unfold claim4; intro X _ Y _ u l x h e; rw [dite_eq_left h]; exact e⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X _ n ⟨m, rfl⟩ x y h; exact m.monotone h⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro X _ y h z s t; exact h, by
  unfold claim6; intro X _ n hn x S hS; rw [hS x, dite_eq_left hn]; have h := hn.choose_spec; constructor
  · rintro ⟨y, rfl⟩; have e := hn.choose.idempotent y; rwa [h] at e ⊢
  · intro e; exact ⟨x, by rw [h]; exact e⟩⟩

theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro X _ y h z s t _; exact h, by
  unfold claim7; rintro X _ S hS n x y hy rfl; rw [dite_eq_left hS]; have h := hS.choose_spec; have hy2 : y ∈ hS.choose := by (rw [← SetLike.mem_coe, h]; exact hy)
  exact hS.choose.giRestrict.gc x ⟨y, hy2⟩⟩

theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intro X _ y h z hz; exact ⟨h, fun _ => hz⟩, by
  unfold claim8; intro X _ n hn S hS e; rw [dite_eq_left hn] at e; rw [dite_eq_left hS]; have h := hn.choose_spec; have h2 := hS.choose_spec; have e2 : hS.choose = hn.choose.toSublocale := SetLike.coe_injective (h2.trans e); rw [e2]; funext x; show n x = (hn.choose.toSublocale.restrict x : X); rw [Nucleus.restrict_toSublocale]; exact (congrFun h x).symm⟩

end GapNucleusJC1.Proofs
