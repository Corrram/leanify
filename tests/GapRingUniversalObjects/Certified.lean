import GapRingUniversalObjects.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRingUniversalObjects.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRingUniversalObjects "article.tex" using GapRingUniversalObjects.Proofs
