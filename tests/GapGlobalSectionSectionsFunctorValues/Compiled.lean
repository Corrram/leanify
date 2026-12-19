import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A global section as a compatible family.
Regenerate the pin with

    lake exe leanify prepare tests/GapGlobalSectionSectionsFunctorValues/article.tex --lean tests/GapGlobalSectionSectionsFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGlobalSectionSectionsFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGlobalSectionSectionsFunctorValues "article.tex" "fnv1a64:f602727e9f66f5b3" with GapGlobalSectionSectionsFunctorValues.vocabulary
