import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Refinements and homotopy.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverFamilies/article.tex --lean tests/GapHypercoverFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverFamilies "article.tex" "fnv1a64:7572a77dedd390e7" with GapHypercoverFamilies.vocabulary
