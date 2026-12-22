import GapUnblockJB1177.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1177.Proofs
open GapUnblockJB1177 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.m
  let _ := z.op
  exact StrongDual.toLp_apply z.h z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  let _ := z.m
  let _ := z.op
  exact map_add (StrongDual.toLp z.μ 2) z.f z.g⟩

end GapUnblockJB1177.Proofs
