import GapPointedGaloisObjects.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPointedGaloisObjects.Proofs
open GapPointedGaloisObjects Leanify.Types CategoryTheory

theorem pointExists {C : Type} [Leanify.Types.SmallCategory C] [GaloisCategory C] (P : JFPDnGaloisOf C) :
    JFPDnGaloisInhabitedOf P := ⟨P.2.pt⟩
theorem pointMap {C : Type} [Leanify.Types.SmallCategory C] [GaloisCategory C] (P : JFPDnGaloisHomOf C) :
    JFPDnGaloisPointOf P := P.2.2.2.comp
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply pointExists⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply pointMap⟩

end GapPointedGaloisObjects.Proofs
