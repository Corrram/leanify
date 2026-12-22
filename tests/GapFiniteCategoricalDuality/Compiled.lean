import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Duality for finite dimensional module objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteCategoricalDuality/article.tex --lean tests/GapFiniteCategoricalDuality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteCategoricalDuality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteCategoricalDuality "article.tex" "fnv1a64:3dcce61f7db3e0de" with GapFiniteCategoricalDuality.vocabulary
