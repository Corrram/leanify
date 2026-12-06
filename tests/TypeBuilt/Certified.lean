import TypeBuilt.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeBuilt.certificate`: every verified claim of `article.tex` holds.
`TypeBuilt.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeBuilt "article.tex" using TypeBuilt.Proofs
