import GapInverseSequenceDiagrams.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInverseSequenceDiagrams.Proofs
open GapInverseSequenceDiagrams Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  rcases A with ⟨X,f⟩
  exact congrArg (fun g => (⟨X,g⟩ : Leanify.Types.JFISqQTowerOf C)) (funext (CategoryTheory.Functor.ofOpSequence_map_homOfLE_succ f))⟩

end GapInverseSequenceDiagrams.Proofs
