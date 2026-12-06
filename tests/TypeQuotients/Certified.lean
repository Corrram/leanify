import TypeQuotients.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeQuotients.certificate`: every verified claim of `article.tex` holds.
`TypeQuotients.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeQuotients "article.tex" using TypeQuotients.Proofs
