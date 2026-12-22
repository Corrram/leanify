import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Entries of the unoriented incidence matrix.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphIncidenceEntries/article.tex --lean tests/GapGraphIncidenceEntries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphIncidenceEntries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphIncidenceEntries "article.tex" "fnv1a64:aa33f9e0dbba4dc5" with GapGraphIncidenceEntries.vocabulary
