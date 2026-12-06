import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment D: modules over a ring of the article (simple, semisimple, faithfully flat, invertible, reflexive),
rank conditions of rings, Dedekind and Henselian rings, real closed and totally real fields, the
rank of a set of vectors, the polar form, the permanent, and operations on polynomials.
Regenerate the pin with

    lake exe leanify prepare tests/GapModules/article.tex --lean tests/GapModules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModules "article.tex" "fnv1a64:4f459a1cc0cebd0d" with GapModules.vocabulary
