import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusions of bounded sublattices.
Regenerate the pin with

    lake exe leanify prepare tests/GapSublatticeInclusionMaps/article.tex --lean tests/GapSublatticeInclusionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSublatticeInclusionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSublatticeInclusionMaps "article.tex" "fnv1a64:6764cd715d5c522c" with GapSublatticeInclusionMaps.vocabulary
