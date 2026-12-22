import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of homology segments.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologySegmentMorphisms/article.tex --lean tests/GapHomologySegmentMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologySegmentMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologySegmentMorphisms "article.tex" "fnv1a64:9175791759ddb564" with GapHomologySegmentMorphisms.vocabulary
