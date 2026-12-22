import GapUnblockJB522.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB522.Proofs
open GapUnblockJB522 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  let _ := p.m
  let _ := p.b
  let _ := p.c
  let _ := p.hμ
  let _ := p.hρ
  exact (p.v.aemeasurable_limRatio p.h).ae_eq_mk⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  let _ := p.m
  let _ := p.b
  let _ := p.c
  let _ := p.hμ
  let _ := p.hρ
  exact p.v.withDensity_limRatioMeas_eq p.h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ p
  let _ := p.m
  let _ := p.b
  let _ := p.c
  let _ := p.hμ
  let _ := p.hρ
  exact p.v.measure_limRatioMeas_top p.h⟩

end GapUnblockJB522.Proofs
