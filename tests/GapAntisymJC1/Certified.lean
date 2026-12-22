import GapAntisymJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAntisymJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAntisymJC1 "article.tex" using GapAntisymJC1.Proofs
