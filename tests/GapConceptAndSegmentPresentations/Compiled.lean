import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Formal concepts and initial segments.
Regenerate the pin with

    lake exe leanify prepare tests/GapConceptAndSegmentPresentations/article.tex --lean tests/GapConceptAndSegmentPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConceptAndSegmentPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConceptAndSegmentPresentations "article.tex" "fnv1a64:822f500f5b8dcda0" with GapConceptAndSegmentPresentations.vocabulary
