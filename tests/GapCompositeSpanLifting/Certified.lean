import GapCompositeSpanLifting.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCompositeSpanLifting.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCompositeSpanLifting "article.tex" using GapCompositeSpanLifting.Proofs
