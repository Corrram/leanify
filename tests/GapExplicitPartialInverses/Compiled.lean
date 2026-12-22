import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constructing partial inverses.
Regenerate the pin with

    lake exe leanify prepare tests/GapExplicitPartialInverses/article.tex --lean tests/GapExplicitPartialInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExplicitPartialInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExplicitPartialInverses "article.tex" "fnv1a64:42ec42e9872eefe0" with GapExplicitPartialInverses.vocabulary
