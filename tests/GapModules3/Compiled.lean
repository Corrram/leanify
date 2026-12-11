import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): segment D, round 3: torsion and Baer modules, standard open immersions, extensions of bounded exponent, differential algebras and Liouville extensions, weakly étale, quadratic, separably generated, transcendentally separable, totally split and epimorphic algebras, algebras with the constants of the base, Engelian Lie algebras and the derived length.
Regenerate the pin with

    lake exe leanify prepare tests/GapModules3/article.tex --lean tests/GapModules3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModules3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModules3 "article.tex" "fnv1a64:b0153d2c98cffe6d" with GapModules3.vocabulary
