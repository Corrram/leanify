import GapUnblockJB1283.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1283.Proofs
open GapUnblockJB1283 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ring
  let _ := z.alg
  let _ := z.fd
  let _ := z.simple
  let _ := z.cartan
  exact map_add (Leanify.Types.JBGeckRecoveredIso z) z.x z.y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ring
  let _ := z.alg
  let _ := z.fd
  let _ := z.simple
  let _ := z.cartan
  exact (Leanify.Types.JBGeckRecoveredIso z).map_lie z.x z.y⟩

end GapUnblockJB1283.Proofs
