import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordered ring homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedRingMapDescriptions/article.tex --lean tests/GapOrderedRingMapDescriptions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedRingMapDescriptions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedRingMapDescriptions "article.tex" "fnv1a64:25ca211399fc7f13" with GapOrderedRingMapDescriptions.vocabulary
