import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections and stalks of a module on a spectrum.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineModuleStalks/article.tex --lean tests/GapAffineModuleStalks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineModuleStalks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineModuleStalks "article.tex" "fnv1a64:8f0d28d05ad931e6" with GapAffineModuleStalks.vocabulary
