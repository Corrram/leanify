import GapUnblockJB955.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB955.Proofs
open GapUnblockJB955 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (z.H.eq_diag_path z.p).1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact (z.H.eq_diag_path z.p).2⟩

end GapUnblockJB955.Proofs
