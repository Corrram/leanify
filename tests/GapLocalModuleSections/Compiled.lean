import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Locally constant modules and their sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalModuleSections/article.tex --lean tests/GapLocalModuleSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalModuleSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalModuleSections "article.tex" "fnv1a64:90d83e6cfc8c9dd5" with GapLocalModuleSections.vocabulary
