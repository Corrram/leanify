import GapUnblockJB791.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB791.Proofs
open GapUnblockJB791 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.d
  exact lp.zeroBasis_apply z.i⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ := z.d
  change (∑' j, lp.single (E := fun _ : z.ι => ℝ) 1 z.i z.t j) = z.t
  rw [tsum_eq_single z.i (fun j hj => lp.single_apply_ne _ _ _ hj), lp.single_apply_self]⟩

end GapUnblockJB791.Proofs
