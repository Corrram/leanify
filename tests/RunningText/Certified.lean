import RunningText.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `RunningText.certificate`: every verified claim of `article.tex` holds.
`RunningText.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify RunningText "article.tex" using RunningText.Proofs
