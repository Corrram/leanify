import TypeProducts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeProducts.certificate`: every verified claim of `article.tex` holds.
`TypeProducts.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeProducts "article.tex" using TypeProducts.Proofs
