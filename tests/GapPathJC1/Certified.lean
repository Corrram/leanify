import GapPathJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPathJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPathJC1 "article.tex" using GapPathJC1.Proofs
