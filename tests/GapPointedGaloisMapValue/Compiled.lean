import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The selected point is preserved by a map of pointed Galois objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointedGaloisMapValue/article.tex --lean tests/GapPointedGaloisMapValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointedGaloisMapValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointedGaloisMapValue "article.tex" "fnv1a64:7d3f3a626f48e605" with GapPointedGaloisMapValue.vocabulary
