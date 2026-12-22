import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying limit of a conical limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedConicalDiagrams/article.tex --lean tests/GapEnrichedConicalDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedConicalDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedConicalDiagrams "article.tex" "fnv1a64:f1bd615c4a456b98" with GapEnrichedConicalDiagrams.vocabulary
