import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Module projections and projective resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleUniversalPresentations/article.tex --lean tests/GapModuleUniversalPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleUniversalPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleUniversalPresentations "article.tex" "fnv1a64:0c2a3895d18ae5a9" with GapModuleUniversalPresentations.vocabulary
