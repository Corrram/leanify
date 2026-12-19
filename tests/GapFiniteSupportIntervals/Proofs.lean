import GapFiniteSupportIntervals.Article

namespace GapFiniteSupportIntervals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, f, g⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  classical
  rintro ⟨I, f, g⟩
  apply congrArg (fun S : Finset (I →₀ ℤ) => (⟨I, S⟩ : SparseIntegerBox))
  apply Finset.ext
  intro x
  rw [Finsupp.mem_pi, Finset.mem_singleton]
  simp only [Finsupp.mem_rangeSingleton_apply_iff]
  exact ⟨fun h => Finsupp.ext h, fun h i => by rw [h]⟩⟩

end GapFiniteSupportIntervals.Proofs
