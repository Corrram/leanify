import GapUnblockJB1282.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1282.Proofs
open GapUnblockJB1282 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ring
  let _ := z.alg
  let _ := z.fd
  let _ := z.simple
  let _ := z.cartan
  exact congrArg z.f ((Leanify.Types.JBGeckRecoveredIso z).symm_apply_apply z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ring
  let _ := z.alg
  let _ := z.fd
  let _ := z.simple
  let _ := z.cartan
  exact (Leanify.Types.JBGeckRecoveredIso z).symm_apply_apply z.x⟩

end GapUnblockJB1282.Proofs
