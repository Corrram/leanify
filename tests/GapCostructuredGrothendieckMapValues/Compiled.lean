import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a transported costructured arrow through the Grothendieck construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredGrothendieckMapValues/article.tex --lean tests/GapCostructuredGrothendieckMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredGrothendieckMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredGrothendieckMapValues "article.tex" "fnv1a64:3839d6f3882b39c6" with GapCostructuredGrothendieckMapValues.vocabulary
