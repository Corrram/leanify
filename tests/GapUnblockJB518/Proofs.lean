import GapUnblockJB518.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB518.Proofs
open GapUnblockJB518 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact _root_.Asymptotics.isBigOTVS_iff_isBigO⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact _root_.Asymptotics.isLittleOTVS_iff_isLittleO⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact _root_.Asymptotics.isThetaTVS_iff_isTheta⟩

end GapUnblockJB518.Proofs
