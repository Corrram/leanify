import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting the arrow of a projective presentation through an epimorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveLiftComposite/article.tex --lean tests/GapProjectiveLiftComposite/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveLiftComposite.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveLiftComposite "article.tex" "fnv1a64:71f78157ce0f356b" with GapProjectiveLiftComposite.vocabulary
