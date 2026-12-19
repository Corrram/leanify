import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The naturality isomorphism recovers the lax comparison cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxNaturalityIso/article.tex --lean tests/GapLaxNaturalityIso/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxNaturalityIso.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxNaturalityIso "article.tex" "fnv1a64:1336696d208b8a40" with GapLaxNaturalityIso.vocabulary
