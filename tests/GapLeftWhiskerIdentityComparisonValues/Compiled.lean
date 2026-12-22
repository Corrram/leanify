import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left whiskering comparison at the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftWhiskerIdentityComparisonValues/article.tex --lean tests/GapLeftWhiskerIdentityComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftWhiskerIdentityComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftWhiskerIdentityComparisonValues "article.tex" "fnv1a64:1d4857ee88f03aa9" with GapLeftWhiskerIdentityComparisonValues.vocabulary
