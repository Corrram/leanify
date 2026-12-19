import GapFiniteSheafData.Article

namespace GapFiniteSheafData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ d
  let := d.a; let := d.b; exact ⟨⟨d.q,d.h⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ d
  let := d.a; let := d.b; exact ⟨⟨d.q⟩⟩⟩

end GapFiniteSheafData.Proofs
