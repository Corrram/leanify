import GapTapeUpdates.Article

namespace GapTapeUpdates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨t,b,i⟩
  exact Turing.Tape.write_nth b t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,t,b⟩
  exact Turing.Tape.map_write f b t⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨m,q,t⟩
  change Option.map _ (m q t.1) = none ↔ m q t.1 = none
  exact Option.map_eq_none_iff⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨c,l⟩
  change (c.eval l >>= pure) = c.eval l
  exact bind_pure _⟩

end GapTapeUpdates.Proofs
