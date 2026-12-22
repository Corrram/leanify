import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A global section as a map from the constant singleton sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapGlobalSectionCoyonedaValues/article.tex --lean tests/GapGlobalSectionCoyonedaValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGlobalSectionCoyonedaValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGlobalSectionCoyonedaValues "article.tex" "fnv1a64:612fd78246ce1430" with GapGlobalSectionCoyonedaValues.vocabulary
