import GapAlgebraExtensions.Article

/-! # Algebra extensions, generators and homomorphisms -/

namespace GapAlgebraExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ A _ _ p u _ a rfl
  exact p.algebraMap_σ a⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ A _ _ p h _ c _ x _ ⟨rfl, rfl⟩
  exact h.2.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ A _ _ g p _ a rfl
  exact g.2.aeval_val_σ a⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ A _ _ g h f _ p _ q _ ⟨x, rfl, rfl⟩
  exact f.2.2.algebraMap_toAlgHom x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ L _ _ b x hx
  let finite := b.1.property
  obtain ⟨i, rfl⟩ := hx
  exact (b.2.2.h' i).property⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ A _ _ n a
  exact n.neg' a⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro R _ f ⟨e, rfl⟩
  exact e.injective⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro R _ _ S _ _ f x y ⟨e, rfl⟩
  exact map_add e x y⟩

end GapAlgebraExtensions.Proofs
