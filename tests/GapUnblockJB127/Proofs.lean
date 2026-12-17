import GapUnblockJB127.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB127.Proofs
open GapUnblockJB127 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ C
  exact C.2.mem_baseSet_at⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ E
  exact E.mem_base_pretrivializationAt⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ E
  exact E.mem_base_pretrivializationAt⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ g
  exact g.symm⟩

end GapUnblockJB127.Proofs
