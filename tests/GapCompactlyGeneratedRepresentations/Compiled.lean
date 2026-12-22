import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction of compactly generated spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompactlyGeneratedRepresentations/article.tex --lean tests/GapCompactlyGeneratedRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompactlyGeneratedRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompactlyGeneratedRepresentations "article.tex" "fnv1a64:4eee5ce32c1bebd1" with GapCompactlyGeneratedRepresentations.vocabulary
