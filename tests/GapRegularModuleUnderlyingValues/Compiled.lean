import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The object underlying the regular module.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularModuleUnderlyingValues/article.tex --lean tests/GapRegularModuleUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularModuleUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularModuleUnderlyingValues "article.tex" "fnv1a64:0cfebc6dd221a8c9" with GapRegularModuleUnderlyingValues.vocabulary
