import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presheaves of points of monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidPointPresheaves/article.tex --lean tests/GapMonoidPointPresheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidPointPresheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidPointPresheaves "article.tex" "fnv1a64:01b5204200051c3c" with GapMonoidPointPresheaves.vocabulary
