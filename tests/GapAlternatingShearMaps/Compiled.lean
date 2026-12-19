import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent of alternating maps to exterior powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlternatingShearMaps/article.tex --lean tests/GapAlternatingShearMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlternatingShearMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlternatingShearMaps "article.tex" "fnv1a64:8cb8ad5d9a845488" with GapAlternatingShearMaps.vocabulary
