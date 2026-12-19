import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structure maps of a Hopf quotient.
Regenerate the pin with

    lake exe leanify prepare tests/GapHopfQuotientMaps/article.tex --lean tests/GapHopfQuotientMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHopfQuotientMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHopfQuotientMaps "article.tex" "fnv1a64:538d127df2ed057f" with GapHopfQuotientMaps.vocabulary
