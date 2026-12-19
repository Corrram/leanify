import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Infinite places and embeddings.
Regenerate the pin with

    lake exe leanify prepare tests/GapArchimedeanRepresentatives/article.tex --lean tests/GapArchimedeanRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArchimedeanRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArchimedeanRepresentatives "article.tex" "fnv1a64:9c0e038ee4109030" with GapArchimedeanRepresentatives.vocabulary
