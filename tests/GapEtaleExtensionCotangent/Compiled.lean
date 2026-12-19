import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cotangent maps for extensions of algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapEtaleExtensionCotangent/article.tex --lean tests/GapEtaleExtensionCotangent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEtaleExtensionCotangent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEtaleExtensionCotangent "article.tex" "fnv1a64:6bcf46b0e94058b4" with GapEtaleExtensionCotangent.vocabulary
