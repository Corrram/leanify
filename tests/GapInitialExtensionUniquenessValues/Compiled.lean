import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The uniqueness isomorphism for extension by an initial object.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialExtensionUniquenessValues/article.tex --lean tests/GapInitialExtensionUniquenessValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialExtensionUniquenessValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialExtensionUniquenessValues "article.tex" "fnv1a64:2c52881e0bad65ed" with GapInitialExtensionUniquenessValues.vocabulary
