import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions, representations and orbit sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationData/article.tex --lean tests/GapRepresentationData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationData "article.tex" "fnv1a64:66b02dd76ab4b845" with GapRepresentationData.vocabulary
