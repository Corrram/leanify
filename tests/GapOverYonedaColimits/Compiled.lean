import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representables over a colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapOverYonedaColimits/article.tex --lean tests/GapOverYonedaColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOverYonedaColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOverYonedaColimits "article.tex" "fnv1a64:fccb9037a88d93f7" with GapOverYonedaColimits.vocabulary
