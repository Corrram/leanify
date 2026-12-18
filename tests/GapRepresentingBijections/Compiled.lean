import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representing bijections.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentingBijections/article.tex --lean tests/GapRepresentingBijections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentingBijections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentingBijections "article.tex" "fnv1a64:3a05d9d56a5a0378" with GapRepresentingBijections.vocabulary
