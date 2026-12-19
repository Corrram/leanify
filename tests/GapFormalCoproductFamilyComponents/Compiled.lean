import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a map on a formal coproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductFamilyComponents/article.tex --lean tests/GapFormalCoproductFamilyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductFamilyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductFamilyComponents "article.tex" "fnv1a64:fdd4a9f088e9e9c7" with GapFormalCoproductFamilyComponents.vocabulary
