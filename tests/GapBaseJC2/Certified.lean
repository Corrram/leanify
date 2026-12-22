import GapBaseJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBaseJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBaseJC2 "article.tex" using GapBaseJC2.Proofs
