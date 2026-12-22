import GapCofiberTransportMaps.Article

namespace GapCofiberTransportMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X, Y, f⟩
  classical
  intro p g e
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X, Y, f⟩
  classical
  intro p Z
  exact (HomologicalComplex.homotopyCofiber.descEquiv f Z p).apply_symm_apply⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X, Y, f⟩
  classical
  intro F h i
  rfl⟩

end GapCofiberTransportMaps.Proofs
