import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Costructured arrows recover presheaf elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredElementCorrespondences/article.tex --lean tests/GapCostructuredElementCorrespondences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredElementCorrespondences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredElementCorrespondences "article.tex" "fnv1a64:2dc35c4e53003dae" with GapCostructuredElementCorrespondences.vocabulary
