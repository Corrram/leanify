import GapUnblockJB292.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB292.Proofs
open GapUnblockJB292 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X C h
  exact isOpen_sUnion (fun _ ha => h ha)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X C h
  exact isOpen_sUnion (fun _ ha => h ha)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X C h
  exact isOpen_sUnion (fun _ ha => h ha)⟩

end GapUnblockJB292.Proofs
