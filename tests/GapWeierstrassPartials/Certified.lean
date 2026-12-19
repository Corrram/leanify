import GapWeierstrassPartials.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWeierstrassPartials.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWeierstrassPartials "article.tex" using GapWeierstrassPartials.Proofs
