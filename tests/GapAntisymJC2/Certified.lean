import GapAntisymJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAntisymJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAntisymJC2 "article.tex" using GapAntisymJC2.Proofs
