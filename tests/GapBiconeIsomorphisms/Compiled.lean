import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bicone comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiconeIsomorphisms/article.tex --lean tests/GapBiconeIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiconeIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiconeIsomorphisms "article.tex" "fnv1a64:fc91213f30b34593" with GapBiconeIsomorphisms.vocabulary
