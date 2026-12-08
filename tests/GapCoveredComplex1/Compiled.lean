import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations that the ledger had skipped as said in other words: each claim uses the existing phrase.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoveredComplex1/article.tex --lean tests/GapCoveredComplex1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoveredComplex1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["complex"]

#leanify_article GapCoveredComplex1 "article.tex" "fnv1a64:a65c8791239ea3be" with GapCoveredComplex1.vocabulary
