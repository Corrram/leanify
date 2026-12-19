import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction and extension of coherent sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapCondensedSiteComparisons/article.tex --lean tests/GapCondensedSiteComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCondensedSiteComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCondensedSiteComparisons "article.tex" "fnv1a64:f4e92487a2367a7e" with GapCondensedSiteComparisons.vocabulary
