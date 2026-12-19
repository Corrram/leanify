import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representatives in homogeneous localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomogeneousFractionRepresentatives/article.tex --lean tests/GapHomogeneousFractionRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomogeneousFractionRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomogeneousFractionRepresentatives "article.tex" "fnv1a64:e1a4d7747192af9c" with GapHomogeneousFractionRepresentatives.vocabulary
