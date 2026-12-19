import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a map over a presheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedYonedaPresheafMappings/article.tex --lean tests/GapRestrictedYonedaPresheafMappings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedYonedaPresheafMappings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedYonedaPresheafMappings "article.tex" "fnv1a64:f4d1fcf880425994" with GapRestrictedYonedaPresheafMappings.vocabulary
