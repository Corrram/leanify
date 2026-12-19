import GapParallelWitnesses.Article

namespace GapParallelWitnesses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,⟨a,h⟩⟩
  exact (Computation.parallelRec (S := S) (fun n => {c // c ∈ S ∧ n ∈ c}) (fun c hc n hn => ⟨c,hc,hn⟩) h).property⟩

end GapParallelWitnesses.Proofs
