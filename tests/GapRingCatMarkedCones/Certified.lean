import GapRingCatMarkedCones.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRingCatMarkedCones.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRingCatMarkedCones "article.tex" using GapRingCatMarkedCones.Proofs
