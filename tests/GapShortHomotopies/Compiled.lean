import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The middle equation of a homotopy.
Regenerate the pin with

    lake exe leanify prepare tests/GapShortHomotopies/article.tex --lean tests/GapShortHomotopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShortHomotopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShortHomotopies "article.tex" "fnv1a64:ca7ad3ad8533ab39" with GapShortHomotopies.vocabulary
