import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, 2026-12-10, batch QB checkpoint 2): the maximal nilpotent ideal of a Lie algebra; restricted power series, Gauss norms, formal inverses, logarithms and the Bernoulli power series; absorbing filters and approximate identities; the logarithm of a power in a monoid and the arc length on the circle; vertical integrability; primary components, scalars without zero divisors on a module, submonoids of inverses in localizations, augmentation ideals, adic Cauchy sequences, exceptional linear automorphisms, Hecke triples, elemental subalgebras, saturations, isotypic components, central series of additive groups, inertia subgroups and the primes over an ideal in a Dedekind domain.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceQB4/article.tex --lean tests/GapDeviceQB4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceQB4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceQB4 "article.tex" "fnv1a64:4a45e49c18e5e397" with GapDeviceQB4.vocabulary
