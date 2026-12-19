import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the coyoneda comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapContravariantCoyonedaColimits/article.tex --lean tests/GapContravariantCoyonedaColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContravariantCoyonedaColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContravariantCoyonedaColimits "article.tex" "fnv1a64:85bfdb56d2687cb1" with GapContravariantCoyonedaColimits.vocabulary
