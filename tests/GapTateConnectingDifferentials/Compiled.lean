import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The connecting map in Tate cohomology.
Regenerate the pin with

    lake exe leanify prepare tests/GapTateConnectingDifferentials/article.tex --lean tests/GapTateConnectingDifferentials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTateConnectingDifferentials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTateConnectingDifferentials "article.tex" "fnv1a64:0bf333d3a5ba53f7" with GapTateConnectingDifferentials.vocabulary
