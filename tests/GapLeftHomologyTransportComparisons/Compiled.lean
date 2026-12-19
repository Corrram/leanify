import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality of left and right homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftHomologyTransportComparisons/article.tex --lean tests/GapLeftHomologyTransportComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftHomologyTransportComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftHomologyTransportComparisons "article.tex" "fnv1a64:70de2c825c26776e" with GapLeftHomologyTransportComparisons.vocabulary
