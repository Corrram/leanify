import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right whiskering comparison at the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightWhiskerIdentityComparisonValues/article.tex --lean tests/GapRightWhiskerIdentityComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightWhiskerIdentityComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightWhiskerIdentityComparisonValues "article.tex" "fnv1a64:d1272c4c3f1f32ee" with GapRightWhiskerIdentityComparisonValues.vocabulary
