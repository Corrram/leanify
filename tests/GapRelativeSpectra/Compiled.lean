import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps between relative spectra and affine group schemes.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeSpectra/article.tex --lean tests/GapRelativeSpectra/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeSpectra.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeSpectra "article.tex" "fnv1a64:a88f4a7d53858b9b" with GapRelativeSpectra.vocabulary
