import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral representatives of ideal classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegralIdealRepresentatives/article.tex --lean tests/GapIntegralIdealRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegralIdealRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegralIdealRepresentatives "article.tex" "fnv1a64:80befc495dde338d" with GapIntegralIdealRepresentatives.vocabulary
