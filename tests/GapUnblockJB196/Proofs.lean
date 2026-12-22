import GapUnblockJB196.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB196.Proofs
open GapUnblockJB196 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ p
  exact CompositionSeries.toList_nodup p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  exact fun _ _ c h => p.inf h (p.refl c)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ p
  exact p.property⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  let := p.lat
  exact fun x s => le_antisymm (p.h.inf_sSup_le_iSup_inf x s) (iSup_le fun y => iSup_le fun hy => inf_le_inf_left x (le_sSup hy))⟩

end GapUnblockJB196.Proofs
