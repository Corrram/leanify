import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing a free group basis.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupBasisChanges/article.tex --lean tests/GapFreeGroupBasisChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupBasisChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupBasisChanges "article.tex" "fnv1a64:5e032a207cac0d50" with GapFreeGroupBasisChanges.vocabulary
