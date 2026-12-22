import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a compatible family through an effective epimorphic family.
Regenerate the pin with

    lake exe leanify prepare tests/GapEffectiveFamilyFactors/article.tex --lean tests/GapEffectiveFamilyFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEffectiveFamilyFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEffectiveFamilyFactors "article.tex" "fnv1a64:13978bf3458145ee" with GapEffectiveFamilyFactors.vocabulary
