import GapHindmanStreams.Article

namespace GapHindmanStreams.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M, s, a⟩
  intro m hm; exact Hindman.FP.mul hm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨M, s, a⟩
  intro m hm; exact Hindman.FS.add hm⟩

end GapHindmanStreams.Proofs
