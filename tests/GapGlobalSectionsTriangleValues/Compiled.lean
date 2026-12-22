import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The triangle identity at a constant sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapGlobalSectionsTriangleValues/article.tex --lean tests/GapGlobalSectionsTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGlobalSectionsTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGlobalSectionsTriangleValues "article.tex" "fnv1a64:3a149d69e456b61d" with GapGlobalSectionsTriangleValues.vocabulary
