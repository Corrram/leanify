import GapHyperJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHyperJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHyperJC2 "article.tex" using GapHyperJC2.Proofs
