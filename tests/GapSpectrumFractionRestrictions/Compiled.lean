import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of fractions on spectra.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectrumFractionRestrictions/article.tex --lean tests/GapSpectrumFractionRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectrumFractionRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectrumFractionRestrictions "article.tex" "fnv1a64:aaee573d64d8d46c" with GapSpectrumFractionRestrictions.vocabulary
