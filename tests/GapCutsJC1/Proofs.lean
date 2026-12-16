import GapCutsJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapCutsJC1.Proofs
open GapCutsJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ A ⟨L, rfl⟩ a ha b hb; exact L.sup_mem ha hb⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ A ⟨L, rfl⟩ B h p hp; exact BooleanSubalgebra.closure_le.2 h hp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ A B h p hp; exact (h p).2 (BooleanSubalgebra.subset_closure hp)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X _ c x y ⟨hx, hy⟩; have h := DedekindCut.upperBounds_left c; rw [← h] at hy; exact hy hx⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X _ c x y A h rfl; exact (h y).trans Iff.rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X _ c x y A h rfl; exact (h y).trans Iff.rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ x y h; exact DedekindCut.principal_inj.1 h⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X _ c x A h rfl; have e : A = DedekindCut.left c := Set.ext h; subst e; exact (DedekindCut.principal_sSup_left c).symm⟩

theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; rintro X _ Y _ z ⟨e, rfl⟩ s t _ x y; exact e.le_iff_le, by
  unfold claim8; rintro X _ Y _ f ⟨e, rfl⟩ x c rfl; rw [dite_eq_left (fun x y => e.le_iff_le)]; exact DedekindCut.factorEmbedding_principal _ x⟩

end GapCutsJC1.Proofs
