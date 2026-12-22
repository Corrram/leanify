import GapUnblockJB774.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB774.Proofs
open GapUnblockJB774 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact smoothSheafCommRing.evalHom_germ _ _ _ _ _ _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.c
  exact _root_.Topology.CWComplex.OneSkeletonGraph.isLink_iff_pair z.e z.x z.y⟩

end GapUnblockJB774.Proofs
