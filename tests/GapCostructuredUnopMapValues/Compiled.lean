import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A costructured arrow in the opposite category gives a structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredUnopMapValues/article.tex --lean tests/GapCostructuredUnopMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredUnopMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredUnopMapValues "article.tex" "fnv1a64:bacfcc282c8185f2" with GapCostructuredUnopMapValues.vocabulary
