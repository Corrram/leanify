import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generating over intermediate subalgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratingOverSubalgebras/article.tex --lean tests/GapGeneratingOverSubalgebras/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratingOverSubalgebras.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratingOverSubalgebras "article.tex" "fnv1a64:1baa90c37c90e4f4" with GapGeneratingOverSubalgebras.vocabulary
