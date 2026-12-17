import GapUnblockJB206.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB206.Proofs
open GapUnblockJB206 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X
  let := X.2.2
  exact ⟨(X.1.asOver X.2.1).hom⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X
  exact fun U => map_zero (CategoryTheory.ConcreteCategory.hom (X.presheaf.map (CategoryTheory.homOfLE (le_top : U ≤ ⊤)).op))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f
  exact f.2.2.2.w₀⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro f
  let g : SheafOfModules.Hom f.2.1 f.2.2.1 := f.2.2.2
  exact fun U x y => map_add (CategoryTheory.ConcreteCategory.hom (g.val.app U)) x y⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro c
  exact Nat.cast_nonneg c.n⟩

end GapUnblockJB206.Proofs
