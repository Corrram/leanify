import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Overlaps of the tautological prehypercover.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverOverlapProjections/article.tex --lean tests/GapCoverOverlapProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverOverlapProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverOverlapProjections "article.tex" "fnv1a64:2a4c30714212748b" with GapCoverOverlapProjections.vocabulary
