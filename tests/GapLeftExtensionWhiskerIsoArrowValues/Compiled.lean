import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward map of a whiskered left extension isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionWhiskerIsoArrowValues/article.tex --lean tests/GapLeftExtensionWhiskerIsoArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionWhiskerIsoArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionWhiskerIsoArrowValues "article.tex" "fnv1a64:4262595a509c38f1" with GapLeftExtensionWhiskerIsoArrowValues.vocabulary
