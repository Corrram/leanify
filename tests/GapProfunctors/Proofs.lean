import GapProfunctors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapProfunctors.Proofs
open GapProfunctors Leanify.Types CategoryTheory

theorem representedTotal {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (F : UFunctorOf C D) : JFHDTotalOf (JFHDRepresentOf F) :=
  fun X => ⟨F.obj X, ⟨𝟙 (F.obj X)⟩⟩
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h X
  rw [h]
  exact representedTotal _ X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h X Y
  exact (h X Y).1⟩

end GapProfunctors.Proofs
