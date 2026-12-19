import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The successive maps of an inverse diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapInverseSequenceDiagrams/article.tex --lean tests/GapInverseSequenceDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInverseSequenceDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInverseSequenceDiagrams "article.tex" "fnv1a64:7086e1b52bdaa293" with GapInverseSequenceDiagrams.vocabulary
