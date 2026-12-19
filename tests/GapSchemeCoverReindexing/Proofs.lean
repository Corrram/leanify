import GapSchemeCoverReindexing.Article

namespace GapSchemeCoverReindexing.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,U,x⟩
  exact U.covers x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,U,e,x⟩
  exact (U.copy U.I₀ (fun i => U.X (e i)) (fun i => U.f (e i)) e (fun _ => Iso.refl _) (by simp)).exists_eq x⟩

end GapSchemeCoverReindexing.Proofs
