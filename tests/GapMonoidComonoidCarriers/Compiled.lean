import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying monoid of a monoid in comonoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidComonoidCarriers/article.tex --lean tests/GapMonoidComonoidCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidComonoidCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidComonoidCarriers "article.tex" "fnv1a64:5fec4a9467bf2e80" with GapMonoidComonoidCarriers.vocabulary
