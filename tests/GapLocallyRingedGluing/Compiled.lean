import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal property of a locally directed gluing.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocallyRingedGluing/article.tex --lean tests/GapLocallyRingedGluing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocallyRingedGluing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocallyRingedGluing "article.tex" "fnv1a64:115101ec825d14fd" with GapLocallyRingedGluing.vocabulary
