import GapUnblockJB276.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB276.Proofs
open GapUnblockJB276 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨B,F,E,b,f,e,d⟩ p
  exact ⟨d.pretrivializationAt p, d.pretrivialization_mem_atlas p, d.mem_base_pretrivializationAt p⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨R,B,F,E,r,a,m,f,v,b,e,d⟩ p
  exact ⟨d.pretrivializationAt p, d.pretrivialization_mem_atlas p, d.mem_base_pretrivializationAt p⟩⟩

end GapUnblockJB276.Proofs
