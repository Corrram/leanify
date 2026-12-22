import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting a functor through the canonical localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictCanonicalLocalizationValues/article.tex --lean tests/GapStrictCanonicalLocalizationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictCanonicalLocalizationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictCanonicalLocalizationValues "article.tex" "fnv1a64:98c5530ce54b7bc6" with GapStrictCanonicalLocalizationValues.vocabulary
