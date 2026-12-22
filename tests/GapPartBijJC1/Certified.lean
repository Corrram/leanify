import GapPartBijJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPartBijJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPartBijJC1 "article.tex" using GapPartBijJC1.Proofs
