import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition through principal segments.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrincipalSegmentComposition/article.tex --lean tests/GapPrincipalSegmentComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrincipalSegmentComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrincipalSegmentComposition "article.tex" "fnv1a64:0ec98f99c7398d81" with GapPrincipalSegmentComposition.vocabulary
