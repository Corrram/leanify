import TypeKinds.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeKinds.certificate`: every verified claim of `article.tex` holds.
`TypeKinds.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeKinds "article.tex" using TypeKinds.Proofs
