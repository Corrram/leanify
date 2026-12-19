import GapUnblockJB1087.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1087.Proofs
open GapUnblockJB1087 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.p
  let _ := z.h
  let _ := z.hC
  let _ := z.hL
  exact ⟨Alexandrov.isLimit z.F z.J z.U⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.p
  let _ := z.h
  let _ := z.hC
  let _ := z.hL
  exact Alexandrov.isSheaf_principalsKanExtension z.F⟩

end GapUnblockJB1087.Proofs
