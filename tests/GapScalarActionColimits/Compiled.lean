import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalars on module colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapScalarActionColimits/article.tex --lean tests/GapScalarActionColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapScalarActionColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapScalarActionColimits "article.tex" "fnv1a64:6549ebd20aeffc68" with GapScalarActionColimits.vocabulary
