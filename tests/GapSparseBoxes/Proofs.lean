import GapSparseBoxes.Article

namespace GapSparseBoxes.Proofs
open Leanify.Types

open scoped Pointwise in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro f
  apply congrArg (fun s : DFinsupp (fun _ : ℕ => Finset ℕ) => DFinsupp.pi s)
  apply DFinsupp.ext
  intro i
  change Finset.Icc (f i) (f i) = {f i}
  simp⟩

end GapSparseBoxes.Proofs
