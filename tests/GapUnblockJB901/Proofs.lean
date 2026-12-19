import GapUnblockJB901.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB901.Proofs
open GapUnblockJB901 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact z.c.pairing_p_symm_equivI z.s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.c.ancestralRel_iff z.s z.t⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact z.c.isProper_pairing_iff⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact z.c.isRegular_pairing_iff⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact fun h ↦ ⟨h.ne_zero z.s, h.ne_last z.s⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro z _
  rfl⟩

end GapUnblockJB901.Proofs
