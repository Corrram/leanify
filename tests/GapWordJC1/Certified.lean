import GapWordJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWordJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWordJC1 "article.tex" using GapWordJC1.Proofs
