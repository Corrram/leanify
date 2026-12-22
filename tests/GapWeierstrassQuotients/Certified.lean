import GapWeierstrassQuotients.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWeierstrassQuotients.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWeierstrassQuotients "article.tex" using GapWeierstrassQuotients.Proofs
