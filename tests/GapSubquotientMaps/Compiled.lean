import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps between subquotients.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubquotientMaps/article.tex --lean tests/GapSubquotientMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubquotientMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubquotientMaps "article.tex" "fnv1a64:cb2afb4e3e9dd248" with GapSubquotientMaps.vocabulary
