import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Iwasawa structures on finite permutation groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapIwasawaGeneratingFamilies/article.tex --lean tests/GapIwasawaGeneratingFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIwasawaGeneratingFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIwasawaGeneratingFamilies "article.tex" "fnv1a64:6341884640772c25" with GapIwasawaGeneratingFamilies.vocabulary
