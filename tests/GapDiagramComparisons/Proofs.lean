import GapDiagramComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiagramComparisons.Proofs
open GapDiagramComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c h S hs
  obtain ⟨p⟩ := hs
  exact (p.conePointUniqueUpToIso (Limits.limit.isLimit S.2.1)).isIso_hom⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c h S hs
  obtain ⟨p⟩ := hs
  exact ((Limits.colimit.isColimit S.2.1).coconePointUniqueUpToIso p).isIso_hom⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c h S
  exact (Limits.lim.mapIso S.2.2.2).isIso_hom⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C c h S
  exact (Limits.colim.mapIso S.2.2.2).isIso_hom⟩

end GapDiagramComparisons.Proofs
