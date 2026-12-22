import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations as families of sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapSectionsOfRelations/article.tex --lean tests/GapSectionsOfRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSectionsOfRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSectionsOfRelations "article.tex" "fnv1a64:61e4501bd501a169" with GapSectionsOfRelations.vocabulary
