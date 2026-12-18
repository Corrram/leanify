import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite support evidence for dependent families.
Regenerate the pin with

    lake exe leanify prepare tests/GapSupportEvidenceData/article.tex --lean tests/GapSupportEvidenceData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSupportEvidenceData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSupportEvidenceData "article.tex" "fnv1a64:a3001bd0e9f6baf6" with GapSupportEvidenceData.vocabulary
