import Rephrased.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `Rephrased.certificate`: every verified claim of `article.tex` holds
and every definition is well defined. The command also writes `article.leanify.json` and
`article.leanify.tex`. -/

#leanify_certify Rephrased "article.tex" using Rephrased.Proofs
