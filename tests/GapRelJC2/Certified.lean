import GapRelJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRelJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRelJC2 "article.tex" using GapRelJC2.Proofs
