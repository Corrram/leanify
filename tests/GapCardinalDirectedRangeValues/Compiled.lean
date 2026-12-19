import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Small subsets obtained from a smaller ordinal.
Regenerate the pin with

    lake exe leanify prepare tests/GapCardinalDirectedRangeValues/article.tex --lean tests/GapCardinalDirectedRangeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCardinalDirectedRangeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCardinalDirectedRangeValues "article.tex" "fnv1a64:b50bd00fee54b469" with GapCardinalDirectedRangeValues.vocabulary
