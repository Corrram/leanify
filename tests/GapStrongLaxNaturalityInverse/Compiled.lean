import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The naturality comparison of a strong transformation between lax functors is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongLaxNaturalityInverse/article.tex --lean tests/GapStrongLaxNaturalityInverse/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongLaxNaturalityInverse.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongLaxNaturalityInverse "article.tex" "fnv1a64:140bc130cfab438c" with GapStrongLaxNaturalityInverse.vocabulary
