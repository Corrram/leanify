import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of spectral sequences with homology presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralPageComparisons/article.tex --lean tests/GapSpectralPageComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralPageComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralPageComparisons "article.tex" "fnv1a64:3842207f82d526da" with GapSpectralPageComparisons.vocabulary
