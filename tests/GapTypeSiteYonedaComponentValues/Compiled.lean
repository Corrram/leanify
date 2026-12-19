import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The representing map of a sheaf on sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeSiteYonedaComponentValues/article.tex --lean tests/GapTypeSiteYonedaComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeSiteYonedaComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeSiteYonedaComponentValues "article.tex" "fnv1a64:d1fd57bfcc451461" with GapTypeSiteYonedaComponentValues.vocabulary
