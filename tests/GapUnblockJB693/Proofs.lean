import GapUnblockJB693.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB693.Proofs
open GapUnblockJB693 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact Iff.rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.field
  let _ := z.ord
  let _ := z.v
  exact Valued.extensionValuation_apply_coe (z.x : z.K)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.field
  let _ := z.ord
  let _ := z.v
  exact WithVal.strictMono_valueGroupEquiv z.v.v⟩

end GapUnblockJB693.Proofs
