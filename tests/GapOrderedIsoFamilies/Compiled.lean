import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Families of group order isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedIsoFamilies/article.tex --lean tests/GapOrderedIsoFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedIsoFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedIsoFamilies "article.tex" "fnv1a64:028ec03476544ff3" with GapOrderedIsoFamilies.vocabulary
