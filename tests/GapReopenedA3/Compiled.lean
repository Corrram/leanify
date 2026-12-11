import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger skipped before and reopened by the audit of 2026-12-08: actions by automorphisms, left- and right-ordered groups, truncated subtraction, torsors, additive actions, boolean and power-associative rings, resultants, primitive roots of unity, normed groups, the Akra-Bazzi growth condition, products of commuting elements, prime factors, Klein four-groups, function fields, Heyting-regular elements, semisimple Lie algebras, primary modules, finitely presented additive groups, multiples and integer powers, the parts of an element of an l-group; the cyclic shift of the field permutations.
Regenerate the pin with

    lake exe leanify prepare tests/GapReopenedA3/article.tex --lean tests/GapReopenedA3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReopenedA3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReopenedA3 "article.tex" "fnv1a64:c77561c4cd142f43" with GapReopenedA3.vocabulary
