import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under the correspondence between slice maps and sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapSectionCorrespondenceValues/article.tex --lean tests/GapSectionCorrespondenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSectionCorrespondenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSectionCorrespondenceValues "article.tex" "fnv1a64:37527dcfa86b8eec" with GapSectionCorrespondenceValues.vocabulary
