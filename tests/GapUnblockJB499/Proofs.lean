import GapUnblockJB499.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB499.Proofs
open GapUnblockJB499 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  let _ := p.gnorm
  let _ := p.gspace
  let _ := p.op
  let _ := p.smooth
  exact ⟨fun g => ContMDiffSMul.contMDiff_const_smul (I := modelWithCornersSelf ℝ p.G) g⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  let _ := p.gnorm
  let _ := p.gspace
  let _ := p.op
  let _ := p.smooth
  exact ContMDiffSMul.continuousSMul (I := modelWithCornersSelf ℝ p.G) (I' := modelWithCornersSelf ℝ E) ((⊤ : ENat) : WithTop ENat)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  rfl⟩

end GapUnblockJB499.Proofs
