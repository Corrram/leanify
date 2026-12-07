import GapRelMaps1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRelMaps1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRelMaps1 "article.tex" using GapRelMaps1.Proofs
