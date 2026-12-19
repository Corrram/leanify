import GapWordPositions.Article

namespace GapWordPositions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X a ⟨n, w, i⟩
  exact congrArg (fun v => (⟨n, v, i⟩ : WordGapVector X)) (List.Vector.eraseIdx_insertIdx_self (a := a) (v := w) (i := i))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X a w
  exact List.Vector.get_set_same _ _ _⟩

end GapWordPositions.Proofs
