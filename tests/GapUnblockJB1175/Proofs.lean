import GapUnblockJB1175.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1175.Proofs
open GapUnblockJB1175 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.h
  exact z.hf.eventuallyMeasurable_of_eventuallyEq z.hg⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.h
  exact z.hu.comp_eventuallyMeasurable (z.hf.eventuallyMeasurable_of_eventuallyEq z.hg)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  let _ := z.h
  exact z.hu.comp_eventuallyMeasurable (z.hf.eventuallyMeasurable_of_eventuallyEq z.hg) z.ha⟩

end GapUnblockJB1175.Proofs
