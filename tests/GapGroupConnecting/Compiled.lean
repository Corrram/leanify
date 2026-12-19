import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Connecting maps in group homology and cohomology.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupConnecting/article.tex --lean tests/GapGroupConnecting/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupConnecting.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupConnecting "article.tex" "fnv1a64:6fd241d5d9b1096a" with GapGroupConnecting.vocabulary
