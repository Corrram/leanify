import GapUnblockJB159.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB159.Proofs
open GapUnblockJB159 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ f
  let := f.metric
  exact f.isom.injective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let := p.mx
  let := p.my
  let := p.cx
  let := p.cy
  let := p.nx
  let := p.ny
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let := p.mx
  let := p.my
  let := p.mz
  let := p.nz
  exact fun z => iff_of_eq (congrArg (p.point = ·) (congrFun (Metric.toGlue_commute p.hf p.hg) z))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  let := p.metric
  obtain ⟨⟨n,x⟩, h⟩ := Quotient.exists_rep p.point
  exact ⟨n, x, h⟩⟩

end GapUnblockJB159.Proofs
