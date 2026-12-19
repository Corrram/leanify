import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interchanging presheaf diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafInterchangeDiagrams/article.tex --lean tests/GapPresheafInterchangeDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafInterchangeDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafInterchangeDiagrams "article.tex" "fnv1a64:21d3e30b636edd39" with GapPresheafInterchangeDiagrams.vocabulary
