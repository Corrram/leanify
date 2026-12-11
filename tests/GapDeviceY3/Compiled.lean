import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations about more kinds of bundled bijections (relation isomorphisms, star algebra, uniform, Lie algebra, ordered ring, affine and continuous affine isomorphisms, dilation equivalences) and the reflection in a subspace, said through the device of the map that the bundled object is.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceY3/article.tex --lean tests/GapDeviceY3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceY3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceY3 "article.tex" "fnv1a64:98f7d4b12cd95b16" with GapDeviceY3.vocabulary
