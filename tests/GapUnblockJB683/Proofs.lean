import GapUnblockJB683.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB683.Proofs
open GapUnblockJB683 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact ⟨fun h => h.eq_induced, fun h => ⟨h⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  constructor
  · intro h
    let _ : z.B.IsContPerfPair := h
    infer_instance
  · intro h
    let _ : z.B.flip.IsContPerfPair := h
    exact (inferInstance : z.B.flip.flip.IsContPerfPair)⟩

end GapUnblockJB683.Proofs
