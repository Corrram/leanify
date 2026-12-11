import NotionInstances.Compiled
import Leanify.Readable
import Leanify.Library.VectorsModel
import Leanify.Library.StructuresModel
import Leanify.Library.TopologyModel

/-! # The definitions and claims of `article.tex` as Lean

The article draws on the fields `vectors`, `realsets` and `structures`, whose constants are
interpreted in Mathlib by the declarations that the vocabulary names. For every definition,
a Lean definition with the symbol's name, and for every claim `K`: `claimK` (what the
sentence says), `meaningfulK` (every term in it is defined) and `obligationK` (its premises
imply both). Each is tied to the compiled document by a kernel-checked `rfl` theorem. A
notion of the objects of a result's variables takes them as arguments (`halving n f`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics NotionInstances "article.tex"
