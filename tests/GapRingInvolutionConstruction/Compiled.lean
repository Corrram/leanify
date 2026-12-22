import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constructing involutions on rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingInvolutionConstruction/article.tex --lean tests/GapRingInvolutionConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingInvolutionConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingInvolutionConstruction "article.tex" "fnv1a64:f14c18d0ebaf5662" with GapRingInvolutionConstruction.vocabulary
