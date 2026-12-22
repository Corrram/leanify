import GapGeneratingSubsetPresentations.Article

namespace GapGeneratingSubsetPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x
  change Set.range (Subtype.val : x.val → A) = x.val
  ext
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ x
  change Set.range (MvPolynomial.aeval (R := R) x.2.val ∘ MvPolynomial.X) = Set.range x.2.val
  congr 1
  ext
  simp⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ A _ _ G x h
  subst G
  change Set.range (x.1.2.val ∘ x.2) = Set.range x.1.2.val
  exact x.2.surjective.range_comp _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ A _ _ G x _
  change Set.range (Sum.elim x.1.2.val x.2.2) = _
  exact Set.Sum.elim_range _ _⟩

end GapGeneratingSubsetPresentations.Proofs
