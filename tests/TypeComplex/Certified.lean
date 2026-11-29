import TypeComplex.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeComplex.certificate`: every verified claim of `article.tex` holds.
`TypeComplex.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeComplex "article.tex" using TypeComplex.Proofs
