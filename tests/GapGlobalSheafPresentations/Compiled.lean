import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite presentations of sheaves of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapGlobalSheafPresentations/article.tex --lean tests/GapGlobalSheafPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGlobalSheafPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGlobalSheafPresentations "article.tex" "fnv1a64:110ddd6238b969bb" with GapGlobalSheafPresentations.vocabulary
