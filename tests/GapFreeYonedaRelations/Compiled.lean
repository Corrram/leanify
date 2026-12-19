import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations in free Yoneda presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeYonedaRelations/article.tex --lean tests/GapFreeYonedaRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeYonedaRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeYonedaRelations "article.tex" "fnv1a64:894fe42877931a3a" with GapFreeYonedaRelations.vocabulary
