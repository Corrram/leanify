import TypeNotions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeNotions.certificate`: every verified claim of `article.tex` holds.
`TypeNotions.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeNotions "article.tex" using TypeNotions.Proofs
