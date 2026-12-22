import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exact quotients and orders of vanishing.
Regenerate the pin with

    lake exe leanify prepare tests/GapVanishingOrderSequences/article.tex --lean tests/GapVanishingOrderSequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVanishingOrderSequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVanishingOrderSequences "article.tex" "fnv1a64:41365cf1925e1b3e" with GapVanishingOrderSequences.vocabulary
