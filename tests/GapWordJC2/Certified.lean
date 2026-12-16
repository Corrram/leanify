import GapWordJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWordJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWordJC2 "article.tex" using GapWordJC2.Proofs
