import GapUnblockJB194.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB194.Proofs
open GapUnblockJB194 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact OrderType.type_toType p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  exact toWellOrderExtension.surjective p.x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X p
  let := p.lin
  intro _ s hs
  obtain ⟨x,hx,h⟩ := p.wf.has_min s hs
  exact ⟨x,hx,fun y hy => le_of_not_gt (h y hy)⟩⟩

end GapUnblockJB194.Proofs
