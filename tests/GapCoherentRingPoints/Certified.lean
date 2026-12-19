import GapCoherentRingPoints.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoherentRingPoints.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoherentRingPoints "article.tex" using GapCoherentRingPoints.Proofs
