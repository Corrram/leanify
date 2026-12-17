import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical fields, representations and substructures.
Regenerate the pin with

    lake exe leanify prepare tests/GapCanonicalData/article.tex --lean tests/GapCanonicalData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCanonicalData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCanonicalData "article.tex" "fnv1a64:3dea9bb5a9192de5" with GapCanonicalData.vocabulary
