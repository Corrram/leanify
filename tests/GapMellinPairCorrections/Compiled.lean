import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Corrected Mellin transforms and inversion.
Regenerate the pin with

    lake exe leanify prepare tests/GapMellinPairCorrections/article.tex --lean tests/GapMellinPairCorrections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMellinPairCorrections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMellinPairCorrections "article.tex" "fnv1a64:ca9c32292dc16558" with GapMellinPairCorrections.vocabulary
