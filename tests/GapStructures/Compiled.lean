import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): more classes of Mathlib as nouns of types (lattices, normed rings,
magmas and monoids, floor rings, star structures, coalgebras), and the floor of an element of a
floor ring.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructures/article.tex --lean tests/GapStructures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructures "article.tex" "fnv1a64:a984eed4663bd374" with GapStructures.vocabulary
