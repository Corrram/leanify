import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of group homology and cohomology.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupHomologyNaturality/article.tex --lean tests/GapGroupHomologyNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupHomologyNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupHomologyNaturality "article.tex" "fnv1a64:4d18ec64fba47494" with GapGroupHomologyNaturality.vocabulary
