import StatementDefs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `StatementDefs.certificate`: every verified claim of `article.tex` holds
and every definition is well defined. The command also writes `article.leanify.json` and
`article.leanify.tex`. -/

#leanify_certify StatementDefs "article.tex" using StatementDefs.Proofs
