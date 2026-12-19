import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the names of constants.
Regenerate the pin with

    lake exe leanify prepare tests/GapMapsOfNamedLanguages/article.tex --lean tests/GapMapsOfNamedLanguages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMapsOfNamedLanguages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMapsOfNamedLanguages "article.tex" "fnv1a64:24566ace3ece8e42" with GapMapsOfNamedLanguages.vocabulary
