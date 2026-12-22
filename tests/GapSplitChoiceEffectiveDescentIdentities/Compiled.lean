import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent of the section equipped refinement family along itself.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitChoiceEffectiveDescentIdentities/article.tex --lean tests/GapSplitChoiceEffectiveDescentIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitChoiceEffectiveDescentIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitChoiceEffectiveDescentIdentities "article.tex" "fnv1a64:f0570c021fefc1c6" with GapSplitChoiceEffectiveDescentIdentities.vocabulary
