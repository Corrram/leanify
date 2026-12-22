import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The selected summand of a composite of maps of formal coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductMapComposition/article.tex --lean tests/GapFormalCoproductMapComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductMapComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductMapComposition "article.tex" "fnv1a64:329cfd12b6452be5" with GapFormalCoproductMapComposition.vocabulary
