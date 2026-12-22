import GapUnblockJB1774.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1774.Proofs
open GapUnblockJB1774 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.v (((_root_.Topology.IsInducing.opensGI z.h.isInducing).choice_eq _ _).trans ((_root_.Topology.IsInducing.opensGI z.h.isInducing).l_u_eq z.U.val))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ((_root_.Topology.IsInducing.opensGI z.h.isInducing).choice_eq _ _).trans ((_root_.Topology.IsInducing.opensGI z.h.isInducing).l_u_eq z.U.val)⟩

end GapUnblockJB1774.Proofs
