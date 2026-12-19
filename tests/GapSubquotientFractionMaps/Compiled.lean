import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localizing submodules and quotients.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubquotientFractionMaps/article.tex --lean tests/GapSubquotientFractionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubquotientFractionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubquotientFractionMaps "article.tex" "fnv1a64:f0fae2057c64231a" with GapSubquotientFractionMaps.vocabulary
