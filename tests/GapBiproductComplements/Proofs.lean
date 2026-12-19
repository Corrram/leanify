import GapBiproductComplements.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBiproductComplements.Proofs
open GapBiproductComplements Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c z b A
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c z b A
  let _ := A.2.1.down
  exact (CategoryTheory.Limits.kernelBiproductToSubtypeIso A.2.2.1 A.2.2.2).isIso_hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c z b A
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c z b A
  let _ := A.2.1.down
  exact (CategoryTheory.Limits.cokernelBiproductFromSubtypeIso A.2.2.1 A.2.2.2).isIso_hom⟩

end GapBiproductComplements.Proofs
