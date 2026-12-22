import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Internal inversion morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalInverses/article.tex --lean tests/GapInternalInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalInverses "article.tex" "fnv1a64:adca86a3ce08b48e" with GapInternalInverses.vocabulary
