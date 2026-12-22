import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the universal map into global sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapGlobalSectionConeLiftValues/article.tex --lean tests/GapGlobalSectionConeLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGlobalSectionConeLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGlobalSectionConeLiftValues "article.tex" "fnv1a64:a09f3ce2e422269f" with GapGlobalSectionConeLiftValues.vocabulary
