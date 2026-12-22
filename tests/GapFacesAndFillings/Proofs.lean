import GapFacesAndFillings.Article

namespace GapFacesAndFillings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X K F _
  exact (F.1.isRelLowerSet_faces F.2.property).1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro E _ _ K _ S F h x hh
  change F.1 = S at h
  have hK : F.2.val ∈ K.faces := by
    rw [← hh.1, ← h]
    exact F.2.property
  exact K.down_closed hK (Finset.singleton_subset_iff.mpr hh.2) (Finset.singleton_nonempty x)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro t c _
  exact Nat.cast_nonneg _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X F w _ rfl
  exact F.F.is_focused⟩

end GapFacesAndFillings.Proofs
