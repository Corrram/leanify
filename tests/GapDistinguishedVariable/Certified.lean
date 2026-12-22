import GapDistinguishedVariable.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDistinguishedVariable.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDistinguishedVariable "article.tex" using GapDistinguishedVariable.Proofs
