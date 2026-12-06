import TypeDomains.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeDomains.certificate`: every verified claim of `article.tex` holds.
`TypeDomains.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeDomains "article.tex" using TypeDomains.Proofs
