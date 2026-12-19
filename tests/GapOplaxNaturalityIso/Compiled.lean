import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The naturality isomorphism recovers the oplax comparison cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxNaturalityIso/article.tex --lean tests/GapOplaxNaturalityIso/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxNaturalityIso.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxNaturalityIso "article.tex" "fnv1a64:179e89c75d46ddf9" with GapOplaxNaturalityIso.vocabulary
