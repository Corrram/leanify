import GapIndexData.Article

namespace GapIndexData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro b a ⟨o, i⟩ h rfl
  change o = a at h
  subst a
  exact i.toOrd.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro T ⟨S, m⟩ h
  change S = T at h
  subst T
  exact ⟨m⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X f
  ext x
  change (∃ i, f i = x) ↔ ¬True
  exact ⟨fun ⟨i, _⟩ => i.elim, fun h => (h trivial).elim⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X f
  ext i
  exact i.elim⟩

end GapIndexData.Proofs
