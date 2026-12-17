import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality for locally discrete bicategories.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocallyDiscreteLift/article.tex --lean tests/GapLocallyDiscreteLift/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocallyDiscreteLift.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocallyDiscreteLift "article.tex" "fnv1a64:e1f11eb34e449e36" with GapLocallyDiscreteLift.vocabulary
