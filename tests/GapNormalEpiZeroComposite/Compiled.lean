import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The zero composite associated to a normal epimorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalEpiZeroComposite/article.tex --lean tests/GapNormalEpiZeroComposite/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalEpiZeroComposite.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalEpiZeroComposite "article.tex" "fnv1a64:c12ec957a07c4795" with GapNormalEpiZeroComposite.vocabulary
