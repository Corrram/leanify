import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two entries of a section agree after mapping to the common vertex.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulticospanSectionEquation/article.tex --lean tests/GapMulticospanSectionEquation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulticospanSectionEquation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulticospanSectionEquation "article.tex" "fnv1a64:eeb5f4fddb295878" with GapMulticospanSectionEquation.vocabulary
