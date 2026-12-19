import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intertwiners and module maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntertwinerModules/article.tex --lean tests/GapIntertwinerModules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntertwinerModules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntertwinerModules "article.tex" "fnv1a64:9f828c464a8529b0" with GapIntertwinerModules.vocabulary
