import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Amalgamation and joint embeddings.
Regenerate the pin with

    lake exe leanify prepare tests/GapFraisseFamilies/article.tex --lean tests/GapFraisseFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFraisseFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFraisseFamilies "article.tex" "fnv1a64:3e82203d012d934d" with GapFraisseFamilies.vocabulary
