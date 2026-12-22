import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the face comparisons of a four arrow chain.
Regenerate the pin with

    lake exe leanify prepare tests/GapFourArrowFaceComponents/article.tex --lean tests/GapFourArrowFaceComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFourArrowFaceComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFourArrowFaceComponents "article.tex" "fnv1a64:76df86c588828aa1" with GapFourArrowFaceComponents.vocabulary
