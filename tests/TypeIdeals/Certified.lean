import TypeIdeals.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeIdeals.certificate`: every verified claim of `article.tex` holds.
`TypeIdeals.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeIdeals "article.tex" using TypeIdeals.Proofs
