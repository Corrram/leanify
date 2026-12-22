import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transfer to the focal quotient.
Regenerate the pin with

    lake exe leanify prepare tests/GapFocalTransfers/article.tex --lean tests/GapFocalTransfers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFocalTransfers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFocalTransfers "article.tex" "fnv1a64:a95b023d4ad0913a" with GapFocalTransfers.vocabulary
