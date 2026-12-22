import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generators and scalar extension of monic presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootBaseChangeCoordinates/article.tex --lean tests/GapRootBaseChangeCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootBaseChangeCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootBaseChangeCoordinates "article.tex" "fnv1a64:780b954a854fda5f" with GapRootBaseChangeCoordinates.vocabulary
