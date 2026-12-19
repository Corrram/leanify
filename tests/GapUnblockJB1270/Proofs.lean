import GapUnblockJB1270.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1270.Proofs
open GapUnblockJB1270 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  exact congrArg (fun B : LinearMap.BilinForm ℝ (z.P.rootSpan ℝ) => B z.x z.y) (z.P.posRootForm_eq ℝ)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  exact z.P.rootFormIn_isSymm ℝ⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  exact (z.P.posRootForm ℝ).rootLength_pos z.i⟩

end GapUnblockJB1270.Proofs
