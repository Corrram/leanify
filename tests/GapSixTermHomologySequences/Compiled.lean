import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The six terms of the homology sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapSixTermHomologySequences/article.tex --lean tests/GapSixTermHomologySequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSixTermHomologySequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSixTermHomologySequences "article.tex" "fnv1a64:6250bcecf5746486" with GapSixTermHomologySequences.vocabulary
