import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): magmas, cancellative semigroups and monoids, monoids with zero,
ordered monoids and groups with unique products, as nouns and adjectives of types (segment B).
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoids/article.tex --lean tests/GapMonoids/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoids.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoids "article.tex" "fnv1a64:d7351caf1c01211c" with GapMonoids.vocabulary
