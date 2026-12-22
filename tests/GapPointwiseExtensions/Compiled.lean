import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universality of pointwise Kan extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseExtensions/article.tex --lean tests/GapPointwiseExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseExtensions "article.tex" "fnv1a64:6e3a97add77065d9" with GapPointwiseExtensions.vocabulary
