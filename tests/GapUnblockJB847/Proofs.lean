import GapUnblockJB847.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB847.Proofs
open GapUnblockJB847 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.h
  let _ := z.hi
  exact RootPairing.EmbeddedG2.mem_allRoots z.P z.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.h
  exact RootPairing.EmbeddedG2.allRoots_nodup z.P⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ z
  let _ := z.h
  let _ := z.hi
  exact (RootPairing.EmbeddedG2.basis z.P).span_eq⟩

end GapUnblockJB847.Proofs
