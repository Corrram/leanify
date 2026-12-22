import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Componentwise classes of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseClasses/article.tex --lean tests/GapPointwiseClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseClasses "article.tex" "fnv1a64:61e86926f0337d86" with GapPointwiseClasses.vocabulary
