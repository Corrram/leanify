import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing conjugation quandle maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapConjugationQuandleMaps/article.tex --lean tests/GapConjugationQuandleMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConjugationQuandleMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConjugationQuandleMaps "article.tex" "fnv1a64:d9d60a536cc14799" with GapConjugationQuandleMaps.vocabulary
