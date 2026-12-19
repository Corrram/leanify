import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction from a coherent presheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapCondensedEqualizerConstructions/article.tex --lean tests/GapCondensedEqualizerConstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCondensedEqualizerConstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCondensedEqualizerConstructions "article.tex" "fnv1a64:76eb19b4e46e7fc6" with GapCondensedEqualizerConstructions.vocabulary
