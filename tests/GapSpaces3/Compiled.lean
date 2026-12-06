import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): properties of topological, ordered topological and bornological spaces as nouns and adjectives of types: Lindelöf, Tietze, monotone convergence, bounded neighbourhoods, continuous division, local contractibility, delta-generated, Scott and module topologies, projective compact spaces, H-spaces and small inductive dimension.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpaces3/article.tex --lean tests/GapSpaces3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpaces3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpaces3 "article.tex" "fnv1a64:529106b47bfdc95d" with GapSpaces3.vocabulary
