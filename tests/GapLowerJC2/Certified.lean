import GapLowerJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLowerJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLowerJC2 "article.tex" using GapLowerJC2.Proofs
