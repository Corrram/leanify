import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Terms of a mapped projective resolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappedResolutionComponents/article.tex --lean tests/GapMappedResolutionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappedResolutionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappedResolutionComponents "article.tex" "fnv1a64:0249e1f19efade68" with GapMappedResolutionComponents.vocabulary
