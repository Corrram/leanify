import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagrams from two cones.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairedConeDiagrams/article.tex --lean tests/GapPairedConeDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairedConeDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairedConeDiagrams "article.tex" "fnv1a64:1cf4b9ee0f11e5b9" with GapPairedConeDiagrams.vocabulary
