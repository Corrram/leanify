import GapUnblockJB229.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB229.Proofs
open GapUnblockJB229 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro d
  let := d.c
  let := d.d
  exact fun X x => d.δ.d_app x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro d
  let := d.c
  exact fun X x => d.δ.d_app x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro d
  let := d.p.c
  let := d.p.d
  exact fun y => Subsingleton.elim _ y⟩

end GapUnblockJB229.Proofs
