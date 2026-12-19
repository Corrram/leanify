import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the left unitor of graded objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedLeftUnitorNaturality/article.tex --lean tests/GapGradedLeftUnitorNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedLeftUnitorNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedLeftUnitorNaturality "article.tex" "fnv1a64:a60f0b29200c2dce" with GapGradedLeftUnitorNaturality.vocabulary
