import GapPartBijJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPartBijJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPartBijJC2 "article.tex" using GapPartBijJC2.Proofs
