import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullback under an equivalence of descent categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapDescentEquivalenceComponents/article.tex --lean tests/GapDescentEquivalenceComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDescentEquivalenceComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDescentEquivalenceComponents "article.tex" "fnv1a64:c57286bc43652f9d" with GapDescentEquivalenceComponents.vocabulary
