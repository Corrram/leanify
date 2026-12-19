import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity maps of quivers.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuiverIdentities/article.tex --lean tests/GapQuiverIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuiverIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuiverIdentities "article.tex" "fnv1a64:76e88a74ca9d149c" with GapQuiverIdentities.vocabulary
