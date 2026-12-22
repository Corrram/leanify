import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An edge followed by its formal reverse contracts in the free groupoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidCancellation/article.tex --lean tests/GapFreeGroupoidCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidCancellation "article.tex" "fnv1a64:83c21d7f40ef1ed6" with GapFreeGroupoidCancellation.vocabulary
