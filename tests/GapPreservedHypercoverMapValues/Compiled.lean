import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying family of a preserved hypercover.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreservedHypercoverMapValues/article.tex --lean tests/GapPreservedHypercoverMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreservedHypercoverMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreservedHypercoverMapValues "article.tex" "fnv1a64:1ca3b1286421579d" with GapPreservedHypercoverMapValues.vocabulary
