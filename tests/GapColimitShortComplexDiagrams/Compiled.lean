import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The complex on the vertices of three cocones.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitShortComplexDiagrams/article.tex --lean tests/GapColimitShortComplexDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitShortComplexDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitShortComplexDiagrams "article.tex" "fnv1a64:189349f17bcffc2c" with GapColimitShortComplexDiagrams.vocabulary
